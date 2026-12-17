"""Recreate the source inventory and import review. Run with Python 3.11+."""
import functools
import hashlib
import re
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "Proofs"
ENTRY = (ROOT / "scripts/roots.txt").read_text().splitlines()
LIBS = {"Lean", "Init", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible"}
# Preserve line numbers when skipping doc comments, nested comments and strings.
TOKEN = re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
HOLES = re.compile(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|extern|unsafe)\b')

def clean(text):
    out, pos = [], 0
    while match := TOKEN.search(text, pos):
        out.append(text[pos:match.start()])
        end = match.end()
        if match.group() == "/-":
            depth = 1
            while depth:
                op = re.compile(r"/-|-/").search(text, end)
                if not op:
                    raise ValueError("Unterminated block comment")
                depth += 1 if op.group() == "/-" else -1
                end = op.end()
        out.append(" " + "\n" * text.count("\n", match.start(), end))
        pos = end
    return "".join(out) + text[pos:]

def rows(path, lines):
    data = "\n".join(lines) + "\n"
    if "--write" in sys.argv:
        path.write_text(data, encoding="utf-8")
    elif path.read_text(encoding="utf-8") != data:
        sys.exit(f"{path.name} needs updating. Run python3 scripts/audit.py --write")

def main():
    graph, issues = {}, []
    files = sorted(BASE.rglob("*.lean"))
    inventory = ["module\tfile\tsha256"]
    for path in files + sorted((ROOT / "scripts").rglob("*.lean")):
        data = path.read_bytes()
        src = clean(data.decode("utf-8"))
        for m in HOLES.finditer(src):
            issues.append(f"{path.relative_to(ROOT)}:{src.count(chr(10), 0, m.start()) + 1}  {m.group()}")
        if BASE in path.parents:
            mod = ".".join(path.relative_to(BASE).with_suffix("").parts)
            graph[mod] = re.findall(r"(?m)^[ \t]*import[ \t]+(\S+)", src)
            inventory.append(f"{mod}\t{path.relative_to(ROOT).as_posix()}\t{hashlib.sha256(data).hexdigest()}")
    config = tomllib.loads((ROOT / "lakefile.toml").read_text())
    expected = {k.split(".")[0] + ".+" if "." in k else k for k in graph}
    if expected != set(config["lean_lib"][0]["globs"]):
        sys.exit("Lake module list disagrees with the source tree")
    if len(set(k.casefold() for k in graph)) != len(graph):
        sys.exit("Case-insensitive module name collision")
    active = set()

    @functools.cache
    def reach(k):
        if k in active:
            sys.exit(f"Import cycle at {k}")
        if k not in graph:
            if k.split(".")[0] in LIBS:
                return {k}
            sys.exit(f"Missing local module {k}")
        active.add(k)
        seen = {k}
        for j in graph[k]:
            seen.update(reach(j))
        active.remove(k)
        return seen

    missing = set(graph).difference(*(reach(k) for k in ENTRY))
    if missing:
        sys.exit(f"Outside the release import graph: {sorted(missing)}")
    review = ["file\tdirect_import\talso_available_via"]
    for mod, imports in graph.items():
        for i, dep in enumerate(imports):
            via = next((k for j, k in enumerate(imports) if j != i and dep in reach(k)), None)
            if via:
                review.append("Proofs/" + mod.replace(".", "/") + f".lean\t{dep}\t{via}")
    links = []
    for decl, target, path, line in (row.split("\t") for row in
            (ROOT / "docs/declarations.tsv").read_text(encoding="utf-8").splitlines()[1:]):
        if target not in graph or path != "Proofs/" + target.replace(".", "/") + ".lean":
            sys.exit(f"Bad source path for {decl}")
        src = (ROOT / path).read_text(encoding="utf-8").splitlines()
        if not 1 <= int(line) <= len(src) or decl.split(".")[-1] not in src[int(line) - 1]:
            sys.exit(f"Update the line number for {decl}")
        links.append((decl, path, line))
    readme = (ROOT / "README.md").read_text(encoding="utf-8")
    readme_links = re.findall(r"\[`([^`]+)`\]\((Proofs/[^)]+\.lean)#L([0-9]+)\)", readme)
    if set(links) != set(readme_links):
        sys.exit("README links disagree with docs/declarations.tsv")
    print(f"{len(links)} distinct README declarations and their source lines checked")
    rows(ROOT / "docs/sources.tsv", inventory)
    rows(ROOT / "docs/import-review.tsv", review)
    print(f"{len(graph)} modules, {len(ENTRY)} entry points, {len(review)-1} potentially redundant import lines")
    print(f"{len(issues)} source flags, including scripts")
    if issues:
        sys.exit("\n".join(issues))

if __name__ == "__main__":
    main()

"""Validate a stock Lake checkout and summarize the compiled proof audit."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

BUILD = Path(".lake/build")
LIB = BUILD / "lib/lean"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def git(*args, directory="."):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def table(name):
    with Path(name).open(encoding="utf-8") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def checkout():
    commit = git("rev-parse", "HEAD")
    require(commit == os.environ["GITHUB_SHA"], "Wrong checkout")
    require(not git("status", "--porcelain"), "The source tree changed")
    require(not os.getenv("LEAN_PATH") and not os.getenv("LEAN_SRC_PATH"),
            "Unexpected Lean search path")
    require(not Path(".lake/package-overrides.json").exists(), "Local Lake overrides detected")
    manifest = json.loads(Path("lake-manifest.json").read_text())
    base = Path(manifest["packagesDir"])
    packages = manifest["packages"]
    require(len({p["name"] for p in packages}) == len(packages) == 9,
            "Expected the nine locked dependencies")
    rows = ["package\trevision\turl"]
    for p in packages:
        name = p["name"]
        path = base / name
        require(p["type"] == "git" and (path / ".git").exists(), f"Not a git checkout: {name}")
        actual = git("rev-parse", "HEAD", directory=path)
        require(actual == p["rev"], f"Unexpected revision for {name}: {actual}")
        require(not git("status", "--porcelain", "--untracked-files=no", directory=path),
                f"Tracked dependency files changed: {name}")
        rows.append(f"{name}\t{actual}\t{p['url']}")
    return commit, "\n".join(rows) + "\n"


def before_build():
    _, revisions = checkout()
    require(not any(LIB.rglob("*.olean")), "Project objects present before the build")
    print(revisions, end="")


def read_audit(log):
    roots = Path("scripts/roots.txt").read_text().splitlines()
    require(len(roots) == len(set(roots)) == 11, "Unexpected list of audit roots")
    checked = re.findall(r"^(\S+)  \d+ source references checked,", log, re.M)
    results = re.findall(r"^(\S+)  [1-9]\d* modules, [1-9]\d* theorem declarations, "
                         r"dependencies #\[(.*?)\]$", log, re.M)
    require(checked == [r for r, _ in results] == roots, "Incomplete Lean audit")
    for root, deps in results:
        require({x.strip() for x in deps.split(",") if x.strip()} <=
                {"propext", "Quot.sound", "Classical.choice"},
                f"Nonstandard dependency under {root}")
    return len(roots)


def inventory(out):
    entries = table("docs/sources.tsv")
    expected = {Path(*r["module"].split(".")).with_suffix(".olean") for r in entries}
    found = {p.relative_to(LIB) for p in LIB.rglob("*.olean")}
    require(len(expected) == len(entries) == 4261 and expected == found,
            f"Object inventory mismatch: {len(expected - found)} missing, "
            f"{len(found - expected)} extra, {len(entries)} source rows")
    warnings = []
    with (out / "modules.tsv").open("w", encoding="utf-8") as file:
        print("module\tfile\tsource_sha256\tolean_sha256", file=file)
        for entry in entries:
            name, src = entry["module"], Path(entry["file"])
            obj = LIB / Path(*name.split(".")).with_suffix(".olean")
            c = (BUILD / "ir" / obj.relative_to(LIB)).with_suffix(".c")
            for f in (obj, obj.with_suffix(".ilean"), obj.with_suffix(".trace"), c):
                require(f.is_file() and f.stat().st_size > 0, f"Missing or empty file: {f}")
            require(sha(src) == entry["sha256"], f"Source changed: {src}")
            log = json.loads(obj.with_suffix(".trace").read_text())["log"]
            require(any(item["level"] == "trace" and "bin/lean " in item["message"]
                        and str(src) in item["message"] for item in log),
                    f"No compiler invocation for {src}")
            for item in log:
                require(item["level"] != "error", f"Compiler error in {src}")
                if item["level"] == "warning":
                    msg = item["message"]
                    require(not re.search(r"\bsorry(?:Ax)?\b", msg), f"Proof placeholder in {src}")
                    warnings.append((str(src), " ".join(msg.split())))
            print(name, src, entry["sha256"], sha(obj), sep="\t", file=file)
    with (out / "warnings.tsv").open("w", encoding="utf-8") as file:
        writer = csv.writer(file, delimiter="\t", lineterminator="\n")
        writer.writerow(["file", "warning"])
        writer.writerows(warnings)
    return len(found), len(warnings), len({path for path, _ in warnings})


def report(out):
    commit, revisions = checkout()
    require(revisions == (out / "revisions.tsv").read_text(), "Dependency revisions changed")
    require((out / "commit.txt").read_text().split() == [commit, git("rev-parse", "HEAD^{tree}")],
            "Source revision changed")
    num_roots = read_audit((out / "audit.log").read_text())
    num_sources, warnings, affected = inventory(out)
    links = table("docs/declarations.tsv")
    require(len(links) == 188, "Unexpected paper declaration count")
    body = f"""## Lean fresh clone

Commit `{commit}` passed the default build and the second pass with `lake --no-build build`.

| Check | Result |
| --- | --- |
| Git dependencies at locked revisions | 9 |
| Project modules with compiler traces and outputs | {num_sources:,} |
| Completed proof audits | {num_roots} |
| Declaration links checked | {len(links)} |
| Project compiler warnings | {warnings:,} in {affected:,} files |

The proof audits allow only `propext`, `Classical.choice` and `Quot.sound`.
The upstream mathlib cache supplies external dependencies. The project starts with no compiled modules.
"""
    (out / "report.md").write_text(body)
    print(body)


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["dependencies"]:
            before_build()
        case ["report", directory]:
            report(Path(directory))
        case _:
            sys.exit("Usage: python3 scripts/ci.py dependencies | report DIRECTORY")

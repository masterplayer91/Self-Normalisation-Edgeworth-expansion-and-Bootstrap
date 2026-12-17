import Lean

open Lean

/- Run once per entry point, since distinct proof families can reuse declaration names. -/
def main (args : List String) : IO Unit := do
  let [root] := args | throw <| IO.userError "Expected one module name"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {}
  let mut names : Array Name := #[]
  let mut modules := 0
  let mut codegen := 0
  for line in (← IO.FS.lines "docs/sources.tsv").toList.drop 1 do
    let mod := ((line.splitOn "\t").headD "").toName
    let some idx := env.getModuleIdx? mod | continue
    modules := modules + 1
    for ci in env.header.moduleData[idx.toNat]!.constants do
      match ci with
      | .thmInfo info => names := names.push info.name
      | .axiomInfo info =>
        -- Lean may generate unsafe implementation stubs. A safe axiom is a failure.
        if info.isUnsafe then
          codegen := codegen + 1
        else
          throw <| IO.userError s!"Unexpected project axiom {info.name} in {mod}"
      | _ => pure ()
  if modules == 0 || names.isEmpty then
    throw <| IO.userError s!"No project theorems under {root}"
  let mut links := 0
  for line in (← IO.FS.lines "docs/declarations.tsv").toList.drop 1 do
    let [decl, mod, _, _] := line.splitOn "\t" | throw <| IO.userError s!"Invalid declaration row {line}"
    let some expected := env.getModuleIdx? mod.toName | continue
    let some actual := env.getModuleIdxFor? decl.toName | throw <| IO.userError s!"Missing {decl} in {mod}"
    unless expected == actual do
      throw <| IO.userError s!"Incorrect module for {decl}, expected {mod}"
    links := links + 1
  IO.println s!"{root}  {links} source references checked, {codegen} unsafe implementation entries"
  let (_, report) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in report.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected dependency {ax} under {root}"
  IO.println s!"{root}  {modules} modules, {names.size} theorem declarations, dependencies {report.axioms}"

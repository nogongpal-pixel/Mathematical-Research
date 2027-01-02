/-
Model ID: GPT-6 (exact ID unavailable)
Replay the whole dependency closure of the listed statements, including Init,
in an empty trust-level-zero kernel environment.
-/
import Lean
open Lean
abbrev Table := Std.HashMap Name ConstantInfo

partial def visit (env : Environment) (n : Name) : StateT Table IO Unit := do
  if (← get).contains n then return
  let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
  if let .axiomInfo _ := ci then throw <| IO.userError s!"axiom {n}"
  modify fun t => t.insert n ci
  for dep in ci.getUsedConstantsAsSet do visit env dep
  if let .inductInfo v := ci then
    for k in v.all ++ v.ctors do visit env k

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := args.map String.toName
  if roots.isEmpty then throw <| IO.userError "No theorem selected"
  let env ← importModules #[{module := `Count}, {module := `Locality}, {module := `Slice}, {module := `Jet}, {module := `Strata}, {module := `Anchored}, {module := `Strings}, {module := `Inertia}, {module := `KernelGraph}, {module := `Recurrence}, {module := `RankThree}, {module := `Planes}, {module := `Semisimple}, {module := `PoleFilters}] {} 0
  let (_, cs) ← (roots.forM (visit env)).run {}
  let replayed ← Environment.replay cs (← mkEmptyEnvironment 0)
  for (n, _) in cs do
    if !(replayed.contains n) then throw <| IO.userError s!"not replayed {n}"
  for n in roots do
    let some (.thmInfo _) := replayed.find? n | throw <| IO.userError s!"not theorem {n}"
    IO.println s!"checked {n}"
  IO.println s!"PASS: {roots.length} roots, {cs.size} declarations including dependencies, 0 axioms"

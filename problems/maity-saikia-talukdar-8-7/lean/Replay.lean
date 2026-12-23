import Lean
import Lean.Replay

/-! Recheck the selected theorem and its transitive proof dependencies starting
    with an empty kernel environment. No Mathlib declaration is preinstalled. -/
open Lean

abbrev CheckedDecls := Std.HashMap Name ConstantInfo

partial def gather (src : Kernel.Environment) (key : Name) :
    StateT CheckedDecls IO Unit := do
  if (← get).contains key then return
  let some ci := src.find? key | throw (IO.userError s!"Missing declaration {key}")
  if ci.isPartial || ci.isUnsafe then
    throw (IO.userError s!"Not a safe declaration: {key}")
  modify (·.insert key ci)
  match ci with
  | .axiomInfo _ =>
    unless [`propext, `Classical.choice, `Quot.sound].contains key do
      throw (IO.userError s!"Unexpected axiom {key}")
    IO.println s!"Axiom: {key}"
  | .inductInfo i => i.all.forM (gather src)
  | _ => pure ()
  for d in ci.getUsedConstantsAsSet do gather src d

def main (args : List String) : IO Unit := do
  let mod :: ns := args | throw (IO.userError "Give a module and theorem names")
  if ns.isEmpty then throw (IO.userError "Missing theorem name")
  let targets := ns.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  let src := env.toKernelEnv
  let (_, decls) ← (targets.forM fun t => gather src t).run {}
  IO.println s!"Transitive closure: {decls.size} declarations"
  (← IO.getStdout).flush
  let excluded := [`MST87.FiniteCriterion, `MST87.ShortCriterion, `MST87.Initial,
    `MST87.ShortInitial, `MST87.small_initial, `MST87.first_23, `MST87.short_extend,
    `MST87.conjecture_8_7_of_inputs, `MST87.conjecture_8_7_of_short_criterion,
    `sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat]
  for key in excluded do
    if decls.contains key then
      throw (IO.userError s!"Unexpected dependency: {key}")
  IO.println s!"Absent from proof dependencies: {excluded}"
  let empty ← mkEmptyEnvironment 0
  -- Lean's primitive quotient command installs all four Quot declarations
  -- at once. Issue it exactly once, after replaying equality from scratch.
  let (_, eqDecls) ← (gather src `Eq).run {}
  let eqEnv ← empty.replay eqDecls
  let base ← match eqEnv.addDeclCore 0 .quotDecl (cancelTk? := none) with
    | .ok env => pure env
    | .error _ => throw (IO.userError "Kernel rejected the primitive quotient declaration")
  -- Keep kernel declarations between modules, but reset the elaborator's
  -- private-name table. Distinct modules may reuse a local name.
  let mut verified := Environment.ofKernelEnv base.toKernelEnv
  let mut count := 0
  for data in env.header.moduleData do
    let mut pending : CheckedDecls := {}
    for ci in data.constants do
      if let some info := decls[ci.name]? then
        if (verified.toKernelEnv.find? ci.name).isNone then
          pending := pending.insert ci.name info
    unless pending.isEmpty do
      let checked ← verified.replay pending
      verified := Environment.ofKernelEnv checked.toKernelEnv
      count := count + 1
      if count % 100 == 0 then
        IO.println s!"Rechecked {count} nonempty modules"
        (← IO.getStdout).flush
  IO.println s!"Modules with replayed declarations: {count}"
  let kernel := verified.toKernelEnv
  for (n, info) in decls do
    let some ci := kernel.find? n | throw (IO.userError s!"Not replayed: {n}")
    unless ci.type == info.type && ci.levelParams == info.levelParams do
      throw (IO.userError s!"Declaration changed: {n}")
  for target in targets do
    let some (.thmInfo original) := src.find? target | throw (IO.userError "No source theorem")
    let some (.thmInfo checked) := kernel.find? target | throw (IO.userError "No checked theorem")
    unless checked.type == original.type && checked.value == original.value do
      throw (IO.userError "Proof or type changed")
    IO.println s!"PASS: {target} and its dependencies replayed at trust level zero."


import Lean
import Lean.Replay

/- Recheck the project's declarations, with only external dependencies preloaded.
   Collect transitive axioms in the replayed environment. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let isLocal := fun (m : Name) => (`Lang12).isPrefixOf m
  let env ← importModules #[{ module := `Lang12 }] {}
  let mut externals : Array Import := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if isLocal mod then
      for dep in data.imports do
        if !isLocal dep.module then
          externals := externals.push dep
  let base ← importModules externals {}
  for mod in base.header.moduleNames do
    if isLocal mod then
      throw <| IO.userError s!"Unexpected project import {mod}"
  IO.println s!"Replaying Lang12 declarations over {base.header.moduleNames.size} imported dependency modules."
  let mut verified := base
  let mut count := 0
  let mut total := 0
  let mut axioms : Lean.CollectAxioms.State := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if isLocal mod then
      count := count + 1
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if c matches .axiomInfo _ then
          throw <| IO.userError s!"Unexpected axiom {c.name}"
        if c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {c.name}"
        -- Independent imports can generate the same equation theorem.
        -- Use the same equality test for theorem types as Lean's importer.
        if let some old := verified.toKernelEnv.find? c.name then
          match old, c with
          | .thmInfo a, .thmInfo b =>
            if a.type == b.type && a.levelParams == b.levelParams && a.all == b.all then
              continue
          | _, _ => pure ()
          throw <| IO.userError s!"Conflicting declaration {c.name}"
        decls := decls.insert c.name c
      -- Distinct modules can have private names with identical short forms.
      -- Keep the kernel environment across modules, resetting elaborator state.
      let checked ← verified.replay decls
      verified := Environment.ofKernelEnv checked.toKernelEnv
      for (n, _) in decls do
        unless (verified.toKernelEnv.find? n).isSome do
          throw <| IO.userError s!"Missing replayed declaration {n}"
        axioms := (((CollectAxioms.collect n).run verified).run axioms).2
      IO.println s!"{mod}  {decls.size} declarations"
      total := total + decls.size

  for n in #[`Lang12.g_checked,
            `Lang12.f_checked,
            `Lang12.b_checked,
            `Lang12.value_checked,
            `Lang12.negative,
            `Lang12.dg_checked,
            `Lang12.df_checked,
            `Lang12.db_checked,
            `Lang12.slope_checked,
            `Lang12.slope_negative,
            `Lang12.both_negative,
            `Lang12.not_alternating] do
    unless verified.toKernelEnv.find? n matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing theorem {n}"
    IO.println s!"Verified {n}"
  for ax in axioms.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"Axioms used: {axioms.axioms}"
  IO.println s!"Kernel replay passed for {total} declarations in {count} modules."

import K3
import Lean

/- Read module data directly. This includes public generated theorems and
   proof projections, even when the declaration namespace differs from its module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameMap Expr := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`K3).isPrefixOf mod then
      IO.println s!"module {mod}"
      for decl in data.constants do
        if decl.isTheorem && !decl.name.isInternal then
          -- Independent imports can both generate the same equation lemma.
          -- Count its unique kernel name once, only after checking its type.
          if let some old := seen.find? decl.name then
            unless decl.name == `K3.Chart.F.eq_1 && old == decl.type do
              throwError "Unexpected duplicate {decl.name} in {mod}"
            IO.println s!"repeated identical equation {decl.name} in {mod}"
          else
            seen := seen.insert decl.name decl.type
            IO.println s!"theorem {decl.name}"

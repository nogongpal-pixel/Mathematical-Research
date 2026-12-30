import MirrorPeriods
import Lean

/- Read module data directly. This includes public generated theorems and
   proof projections, even when the declaration namespace differs from its module. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameMap Expr := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MirrorPeriods).isPrefixOf mod then
      IO.println s!"module {mod}"
      for decl in data.constants do
        if decl.isTheorem && !decl.name.isInternal then
          if let some old := seen.find? decl.name then
            unless old == decl.type do
              throwError "Incompatible type for {decl.name} in {mod}"
            IO.println s!"repeated identical equation {decl.name} in {mod}"
          else
            seen := seen.insert decl.name decl.type
            IO.println s!"theorem {decl.name}"

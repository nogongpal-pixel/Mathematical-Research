import K3
import Lean

/- Diagnostic only. Scan all K3 theorem declarations with a literal conclusion
   K3.ProblemOne, after peeling off top-level binders. This syntactic check
   does not attempt to decide provability or search for equivalent statements. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut direct := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`K3).isPrefixOf mod then
      for decl in data.constants do
        if !decl.isTheorem then continue
        let mut ty := decl.type
        let mut binders := 0
        while ty.isForall do
          binders := binders + 1
          ty := ty.bindingBody!
        if ty.isConstOf `K3.ProblemOne then
          logInfo m!"{decl.name} : {decl.type}"
          count := count + 1
          if binders == 0 then direct := direct + 1
  IO.println s!"theorems_with_literal_conclusion_K3_ProblemOne={count}"
  IO.println s!"of_these_without_top_level_binders={direct}"

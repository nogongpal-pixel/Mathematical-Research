import K3
import Lean

/- Audit aid only. The full dependency closure is checked separately by leanchecker.
   Print the named K3 theorems reached through project declarations, including
   through private helper names and definitions. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`K3).isPrefixOf mod then
      for decl in data.constants do localNames := localNames.insert decl.name
  for target in [`K3.problem_one_of_geometry, `K3.problem_one_of_sample, `K3.problem_one_iff,
                 `K3.midpoint_convergence, `K3.weight_bound, `K3.Green.ghost_eq,
                 `K3.Green.interior_eq, `K3.problem_one_iff_discrepancy,
                 `K3.problem_one_of_sample_geometry, `K3.Dyadic.problem_one_iff_slope,
                 `K3.Dyadic.problem_one_of_estimator, `K3.Dyadic.divergence_of_estimator,
                 `K3.midpoint_cube_bound,
                 `K3.self_dual,
                 `K3.mirror_preserves,
                 `K3.Derivative.hasStrictFDerivAt,
                 `K3.Partial.harmonic,
                 `K3.Partial.analytic_even_decomposition,
                 `K3.Partial.normal_log_limit,
                 `K3.Partial.tangent_potential_limit,
                 `K3.Edge.contrast_limit,
                 `K3.Edge.problem_iff_height,
                 `K3.FirstRow.first_or_second,
                 `K3.Canonical.stable,
                 `K3.problem_one_of_flow_bounds,
                 `K3.problem_one_of_local_bounds] do
    let mut visited : NameSet := {}
    let mut work := [target]
    let mut names : Array String := #[]
    while !work.isEmpty do
      let n := work.head!
      work := work.tail!
      if !visited.contains n && localNames.contains n then
        visited := visited.insert n
        let some ci := env.find? n | throwError "Undeclared name {n}"
        if ci.isTheorem && !n.isInternal then names := names.push n.toString
        work := ci.getUsedConstantsAsSet.toList ++ work
    IO.println s!"[{target}]"
    for n in names.qsort (· < ·) do IO.println n
    IO.println ""

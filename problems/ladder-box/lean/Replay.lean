import Lean
import Lean.Replay

/- Recheck the project's declarations, with only external dependencies preloaded.
   Collect transitive axioms in the replayed environment. -/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let isLocal := fun (m : Name) => (`LadderBox).isPrefixOf m
  let env ← importModules #[{ module := `LadderBox }] {}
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

  for n in [`LadderBox.chain_green, `LadderBox.gapDelta_polynomial_le, `LadderBox.gapDelta_log_sum_le,
            `LadderBox.gapMoment_three, `LadderBox.condMoment_two,
            `LadderBox.bessel_cubic, `LadderBox.Assembly.assemble_cubic,
            `LadderBox.Ordered.box_integrable, `LadderBox.Ordered.box_fullNormalized,
            `LadderBox.Ordered.regularBox_continuation, `LadderBox.Ordered.box_strip,
            `LadderBox.Ordered.complexBox_half_disk,
            `LadderBox.Ordered.first_two_coefficients, `LadderBox.Ordered.box_cubic,
            `LadderBox.OrderedGaps.analytic_faceIntegral,
            `LadderBox.Sector.G_cubic, `LadderBox.Sector.quadratic_A5,
            `LadderBox.OrderedGaps.singletonLog_value,
            `LadderBox.Ordered.first_three_coefficients,
            `LadderBox.OrderedGaps.singletonCubic_integrable,
            `LadderBox.OrderedGaps.pairLog_integrable,
            `LadderBox.OrderedGaps.meanThree_integral,
            `LadderBox.Double.average_G, `LadderBox.Double.across_zeta,
            `LadderBox.Sector.cubic_A6, `LadderBox.Ordered.fourth_integral,
            `LadderBox.Ordered.fourth_iff_boundary,
            `LadderBox.OrderedGaps.pairContribution_zero, `LadderBox.Ratio.score_third,
            `LadderBox.Rates.rows_eval, `LadderBox.Rates.fourth_of_rows,
            `LadderBox.Scalar.paired_reflection, `LadderBox.Scalar.integral_mixed_log,
            `LadderBox.Score.convolution_score, `LadderBox.Score.score_log_affine,
            `LadderBox.Obs.B_eq_J, `LadderBox.Obs.off_diagonal_sum,
            `LadderBox.Double.average_rows, `LadderBox.Obs.scalar_relations,
            `LadderBox.OrderedGaps.rowKernel_integrable, `LadderBox.OrderedGaps.single_eq,
            `LadderBox.OrderedGaps.double_evaluation, `LadderBox.OrderedGaps.all_row_evaluations,
            `LadderBox.Ordered.boundary_identity, `LadderBox.Ordered.fourth_integral_eq,
            `LadderBox.Ordered.four_coefficients, `LadderBox.Ordered.ladder_laurent,
            `LadderBox.Ordered.equation_one, `LadderBox.Double.H_harmonic,
            `LadderBox.Ordered.appendix_cubic, `LadderBox.Ordered.appendix_A3_A6,
            `LadderBox.Ordered.ladder_generating_function, `LadderBox.BesselFormal.all_loops] do
    unless verified.toKernelEnv.find? n matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing theorem {n}"
  for ax in axioms.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"Axioms used: {axioms.axioms}"
  IO.println s!"Kernel replay passed for {total} declarations in {count} modules."

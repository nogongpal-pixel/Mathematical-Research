import K3

#print K3.degree
#print K3.weight
#print K3.cell
#print K3.mid
#print K3.atMid
#print K3.limitWeight
#print K3.sample
#print K3.ProblemOne
#print K3.MissingBridge
#print K3.GeometricInput
#print K3.Diagram
#print K3.Energy.Refinement
#print K3.Energy.Probe
#print K3.SampleInput
#print K3.discrepancy
#check K3.problem_one_of_geometry
#check K3.problem_one_of_sample
#check K3.problem_one_iff
#check K3.asymptotic_of_geometry
#check K3.divergence_of_geometry
#check K3.Green.value_eq
#check K3.sample_green_limit
#check K3.SampleInput.convergence
#check K3.sample_limit_iff
#check K3.weight_unique
#check K3.weight_volume
#check K3.center_zero
#check K3.pairing_nonneg
#check K3.BoundaryTerm.integrated_ghost
#check K3.midpoint_convergence
#check K3.sample_convergence
#check K3.Convergence.weights_uniform
#check K3.Convergence.V_uniform
#check K3.Convergence.gap_integral_bound
#check K3.weight_bound
#check K3.midpoint_bound
#check K3.sample_bound
#check K3.problem_one_iff_discrepancy
#check K3.problem_one_of_sample_geometry
#check K3.Green.ghost_eq
#check K3.Green.interior_eq
#check K3.Green.mode_integrable
#check K3.Green.G_deriv2_continuous
#check K3.Green.G_midpoint
#print K3.Dyadic.a
#print K3.Dyadic.B
#print K3.Dyadic.H
#print K3.Dyadic.D
#print K3.Dyadic.E
#print K3.Dyadic.slope
#check K3.Dyadic.slope_eq
#check K3.Dyadic.slope_limit_iff
#check K3.Dyadic.problem_one_iff_slope
#check K3.Dyadic.problem_one_of_estimator
#check K3.Dyadic.of_estimator_limit
#check K3.Dyadic.rate_upper
#check K3.Dyadic.divergence_of_estimator

#print K3.lead
#print K3.sampleScale
#print K3.sampledRate
#print K3.Normalized
#print Posture.cost
#print K3.μ
#print K3.Convergence.limitPotential
#print K3.Green.value
#check K3.degree_sample
#check K3.mid_cost
#check K3.weight_spec
#check K3.Convergence.identify

/- Compare the two-grid criterion with its literal, expanded statement.
   This checks the type of an existing equivalence, without assuming a limit. -/
open Filter K3 in
#check (K3.Dyadic.problem_one_iff_slope :
  ProblemOne ↔ Tendsto
    (fun r : ℕ => ((6 * (2:ℝ)^r)^2 *
      (atMid (sample r) - atMid (sample (r+1)))) /
      ((3 * Real.log (6 * 2^r) - Real.log 2) / 4))
    atTop (nhds (-(1 / (2 * Real.pi)))))

/- V3 -/

/- Uniform error, range and support of the limiting contact -/
#check K3.limit_ray_bound
#check K3.cube_bound
#check K3.weight_cube_bound
#check K3.midpoint_cube_bound
#check K3.limitWeight_lower
#check K3.limitWeight_upper
#check K3.limitWeight_pos
#check K3.limitWeight_lt_third
#check K3.Localization.localize_weights
#check K3.Localization.mid_contact
#check K3.Localization.opposite_unique
#check K3.Hall.mass
#check K3.Hall.mass_source
#check K3.self_dual
#check K3.contact_symm
#check K3.Strip.concentrate
#check K3.StripArea.upper
#check K3.StripArea.exists_third
#check K3.StripBase.area
#check K3.same_face_unique
#check K3.contact_unique
#check K3.contact_graph
#check K3.mirror_involutive
#check K3.mirror_preserves
#check K3.mirror_order
#check K3.mirror_zero
#check K3.mirror_mid
#check K3.mirror_center

/- Differentiability and strict convexity on the boundary -/
#check K3.Derivative.uniform_error
#check K3.Derivative.hasStrictFDerivAt
#check K3.Derivative.fderiv_apply
#check K3.Derivative.continuous_fderiv
#check K3.Derivative.strict_support
#check K3.Derivative.strict_monotone
#check K3.Derivative.convex
#check K3.Derivative.strict_chord
#check K3.Derivative.strict_facet

/- Partial Legendre transform and flux across rectangles -/
#print K3.Chart.bary
#print K3.Chart.F
#print K3.Partial.S
#print K3.Partial.W
#check K3.Chart.support
#check K3.ChartArea.x_mass
#check K3.ChartArea.y_mass
#check K3.ChartArea.map_mass_all
#check K3.Partial.width_pos
#check K3.Partial.solve
#check K3.Partial.W_u
#check K3.Partial.W_v
#check K3.Partial.W_boundary
#check K3.Partial.W_origin
#check K3.Partial.boundary_trace
#check K3.Partial.trace_kink
#check K3.Partial.green_forcing
#check K3.Partial.trial_value
#check K3.Partial.first_closed
#check K3.Partial.second_closed
#check K3.Partial.complex_gradient
#check K3.Partial.second_derivatives
#check K3.Partial.harmonic

/- Logarithmic field and the analytic remainder -/
#print K3.LogField.L
#print K3.LogField.J
#check K3.LogField.axis
#check K3.LogField.real_axis
#check K3.LogField.holomorphic
#check K3.LogField.cont
#check K3.LogField.J_deriv
#check K3.Partial.continuation
#check K3.Partial.analytic_decomposition
#check K3.Partial.analytic_even_decomposition
#check K3.Partial.normal_error
#check K3.Partial.normal_log_bound
#check K3.Partial.normal_log_limit
#check K3.Partial.tangent_error
#check K3.Partial.tangent_log_limit
#check K3.Partial.S_log_limit
#check K3.Partial.S_ratio_limit
#check K3.Partial.tangent_v_limit
#check K3.Partial.tangent_F_limit
#check K3.Partial.tangent_potential_limit

/- Discrete affine segment, its support, and the off-grid contrast -/
#print K3.FirstRow.score
#print K3.Edge.bend
#print K3.Edge.err
#print K3.Edge.factor
#print K3.Edge.contrast
#print K3.Edge.maxErr
#check K3.FirstRow.affine_strict
#check K3.FirstRow.slope_formula
#check K3.FirstRow.slope_pos
#check K3.FirstRow.slope_lt
#check K3.FirstRow.supportPoint_cell
#check K3.FirstRow.supportPoint_shared
#check K3.FirstRow.supportPoint_tendsto
#check K3.FirstRow.slope_tendsto
#check K3.FirstRow.row_bound
#check K3.FirstRow.first_or_second
#check K3.Edge.expansion
#check K3.Edge.normal_limit
#check K3.Edge.sample_limit
#check K3.Edge.half_limit
#check K3.Edge.origin_grid
#check K3.Edge.end_off_grid
#check K3.Edge.half_off_grid
#check K3.Edge.err_zero
#check K3.Edge.exact_contrast
#check K3.Edge.contrast_limit
#check K3.Edge.log_lower
#check K3.Edge.boundary_lower
#check K3.Edge.max_divergence
#check K3.Edge.problem_iff_height

/- Cone estimate and realized interface weights -/
#check K3.Cone.charge_at
#check K3.Cone.Incidence.integrated
#check K3.Cone.Subdivision.stable
#check K3.Cone.Interfaces.stable
#check K3.Cone.Sides.stable
#check K3.Canonical.covers_endpoints
#check K3.Canonical.seam_covers
#check K3.Canonical.conductance
#check K3.Canonical.stable
#check K3.Activation.active
#check K3.Activation.mass
#check K3.Trial.exists_near
#check K3.Trial.exists_stable
#check K3.Trial.stable

/- Conditional flow and local patch criteria -/
#print K3.ApproxFlow
#print K3.Trial.Bounds
#print K3.FlowBounds
#print K3.LocalBounds
#check K3.Flow.estimate
#check K3.Flow.Tests.error
#check K3.Flow.via_tests
#check K3.Trial.Bounds.energy
#check K3.Trial.error
#check K3.LocalBounds.flows
#check K3.problem_one_of_flow_bounds
#check K3.problem_one_of_local_bounds

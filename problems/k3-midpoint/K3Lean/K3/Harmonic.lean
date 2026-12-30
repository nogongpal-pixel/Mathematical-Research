import K3.Flux
import K3.Rectangular
import K3.Kink

/-! The mixed continuum equation at the edge. Both second derivatives
are witnessed, so a vanishing default value of deriv cannot suffice. -/
open Set Filter
open scoped Topology
noncomputable section
namespace K3.Partial

theorem flux : Rectangular.Flux normal S 0 (1/8) (-width) width where
  fc := normal_cont.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  gc := S_cont.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  first hx hxy hy hu huv hv := first_closed hx.le hxy hy.le hu.le huv hv.le
  second := second

theorem complex_gradient {z : ℂ} (hx : z.re ∈ Ioo (0:ℝ) (1/8))
    (hy : z.im ∈ Ioo (-width) width) :
    DifferentiableAt ℂ (Rectangular.field normal S) z :=
  flux.differentiable hx hy

variable {x y : ℝ}

theorem second_derivatives (hx : x ∈ Ioo (0:ℝ) (1/8)) (hy : y ∈ Ioo (-width) width) :
    ∃ d : ℝ, HasDerivAt (deriv (fun u => W u y)) d x ∧
      HasDerivAt (deriv (W x)) (-d) y := by
  obtain ⟨d,c,h₁,h₂,_,_⟩ := flux.partials hx hy
  refine ⟨d,?_,?_⟩
  · apply h₁.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (W_u hu (Ioo_subset_Icc_self hy)).deriv
  · apply h₂.neg.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with v hv
    exact (W_v (Ioo_subset_Icc_self hx) hv).deriv

theorem harmonic (hx : x ∈ Ioo (0:ℝ) (1/8)) (hy : y ∈ Ioo (-width) width) :
    deriv (deriv (fun u => W u y)) x + deriv (deriv (W x)) y = 0 := by
  obtain ⟨d,h₁,h₂⟩ := second_derivatives hx hy
  rw [h₁.deriv, h₂.deriv, add_neg_cancel]

end K3.Partial

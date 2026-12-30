import K3.Mirror
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Ambient differentiability on the boundary via the contact graph.
Only the base point must belong to the boundary. The two points in the
strict differentiability estimate may approach it from arbitrary directions. -/
open Posture Set Filter Topology
noncomputable section
namespace K3.Derivative
open Convergence K3.Localization

/-- The linear part of a supporting affine function at target y. -/
def linear (y : Boundary) : Ambient →L[ℝ] ℝ :=
  (-2 : ℝ) • ∑ i, y i • (ContinuousLinearMap.proj (φ := fun _ : Fin 4 => ℝ) i :
    Ambient →L[ℝ] ℝ)

theorem linear_apply (y : Boundary) (z : Ambient) : linear y z = -pairing z y := by
  simp [linear, pairing, mul_comm (y _) _]

theorem linear_bound (y w : Boundary) (z : Ambient) :
    ‖(linear y - linear w) z‖ ≤ 8 * dist y w * ‖z‖ := by
  rw [sub_apply, linear_apply, linear_apply, Real.norm_eq_abs,
    neg_sub_neg, pairing, pairing, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * (∑ _i : Fin 4, ‖z‖ * dist y w) := by
      apply mul_le_mul_of_nonneg_left _ zero_le_two
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← mul_sub, abs_mul, ← Real.norm_eq_abs, ← Real.dist_eq, dist_comm (w i)]
      exact mul_le_mul (norm_le_pi_norm z i) (dist_le_pi_dist (⇑y) (⇑w) i)
        dist_nonneg (norm_nonneg _)
    _ = _ := by simp; ring

theorem linear_lipschitz : LipschitzWith 8 linear := by
  refine LipschitzWith.of_dist_le_mul fun y w => ?_
  rw [dist_eq_norm]
  norm_num only [NNReal.coe_ofNat]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (linear_bound y w)

theorem continuous_linear : Continuous linear := linear_lipschitz.continuous

/-- Equality with the supporting affine function. -/
def optimal (z : Ambient) (y : Boundary) : Prop :=
  limitPotential z = dual y - pairing z y

theorem support (z : Ambient) (y : Boundary) :
    dual y - pairing z y ≤ limitPotential z := by
  rw [dual_conjugate]
  exact le_ciSup (isCompact_range (dual_lipschitz.continuous.sub
    (continuous_pairing z))).bddAbove y

theorem optimal_exists (z : Ambient) : ∃ y, optimal z y := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (dual_lipschitz.continuous.sub (continuous_pairing z)).continuousOn
  refine ⟨y, le_antisymm ?_ (support z y)⟩
  rw [dual_conjugate]
  exact ciSup_le fun w => hy (mem_univ w)

theorem optimal_boundary (x y : Boundary) : optimal x y ↔ mirror x = y := by
  rw [← contact_graph, contact_iff, objective, optimal]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem defect (x z : Ambient) (y : Boundary) (hy : optimal z y) :
    pairing x y + limitPotential x - dual y ≤ 4 * dist x z := by
  have hd := potential_lipschitz.dist_le_mul x z
  norm_num only [NNReal.coe_ofNat, Real.dist_eq] at hd
  unfold optimal at hy
  linarith only [pairing_left x z y, (abs_le.mp hd).2, hy]

/-- An ambient perturbation moves every maximizing point by little,
uniformly over all boundary base points. -/
theorem uniform_optimal {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Boundary, ∀ z : Ambient, dist z (x : Ambient) < δ →
    ∀ y, optimal z y → dist y (mirror x) < ε := by
  let O := {p : Boundary × Boundary | dist p.2 (mirror p.1) < ε}
  have ho : IsOpen O := isOpen_lt
    (continuous_snd.dist (mirror.continuous.comp continuous_fst)) continuous_const
  have hs : contact ⊆ O := by
    rintro ⟨x,y⟩ h
    change dist y (mirror x) < ε
    rwa [(contact_graph x y).mp h, dist_self]
  obtain ⟨η,hη,hb⟩ := buffer ho hs
  refine ⟨η/4, by positivity, fun x z hz y hy => hb x y ?_⟩
  rw [dist_comm] at hz
  exact (defect x z y hy).trans_lt (by linarith only [hz])

theorem optimal_near (x : Boundary) {O : Set Boundary}
    (ho : IsOpen O) (hx : mirror x ∈ O) :
    ∀ᶠ z : Ambient in 𝓝 (x : Ambient), ∀ y, optimal z y → y ∈ O := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨δ,hd,hu⟩ := uniform_optimal he
  filter_upwards [Metric.ball_mem_nhds (x : Ambient) hd] with z hz
  exact fun y hy => hs (hu x z hz y hy)

theorem supporting_slopes {z : Ambient} {y : Boundary} (hy : optimal z y) (w : Ambient) :
    limitPotential z - limitPotential w ≤ linear y (z - w) := by
  rw [map_sub, linear_apply, linear_apply]
  unfold optimal at hy
  linarith only [hy, support w y]

/-- The secant error is controlled by displacement times the deviation
of the maximizing point from the reference contact. -/
theorem error_upper {z : Ambient} {y : Boundary} (hy : optimal z y) (w : Ambient)
    (p : Boundary) :
    limitPotential z - limitPotential w - linear p (z-w) ≤ 8 * dist y p * ‖z-w‖ := by
  refine le_trans ?_ (linear_bound y p (z-w))
  rw [Real.norm_eq_abs, sub_apply]
  exact (sub_le_sub (supporting_slopes hy w) le_rfl).trans (le_abs_self _)

theorem error (x : Boundary) (z : Ambient) {y : Boundary} (hy : optimal z y) :
    0 ≤ limitPotential z - limitPotential x - linear (mirror x) (z-⇑x) ∧
    limitPotential z - limitPotential x - linear (mirror x) (z-⇑x) ≤
      8 * dist y (mirror x) * ‖z-⇑x‖ := by
  refine ⟨?_, error_upper hy x (mirror x)⟩
  have h := supporting_slopes ((optimal_boundary x _).mpr rfl) z
  rw [map_sub] at h ⊢
  linarith only [h]

/-- The strict differentiability estimate holds with the same radius
at all base points of the tetrahedral boundary. -/
theorem uniform_error {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Boundary, ∀ z w : Ambient,
    dist z (x : Ambient) < δ → dist w (x : Ambient) < δ →
    |limitPotential z - limitPotential w - linear (mirror x) (z-w)| ≤ ε * ‖z-w‖ := by
  obtain ⟨δ,hd,hn⟩ := uniform_optimal (show 0 < ε/8 by positivity)
  refine ⟨δ,hd,fun x z w hz hw => ?_⟩
  have bound (a b : Ambient) (ha : dist a (x : Ambient) < δ) :
      limitPotential a - limitPotential b - linear (mirror x) (a-b) ≤ ε*‖a-b‖ := by
    obtain ⟨y, hy⟩ := optimal_exists a
    exact (error_upper hy b (mirror x)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hn x a ha y hy]) (norm_nonneg _))
  refine abs_le.mpr ⟨?_, bound z w hz⟩
  have h := bound w z hw
  rw [map_sub, norm_sub_rev] at h
  rw [map_sub]
  linarith only [h]

theorem hasStrictFDerivAt (x : Boundary) :
    HasStrictFDerivAt limitPotential (linear (mirror x)) (x : Ambient) := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,hu⟩ := uniform_error he
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hd, ?_⟩
  rintro ⟨a,b⟩ h
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at h
  rw [Real.norm_eq_abs]
  exact hu x a b h.1 h.2

theorem hasFDerivAt (x : Boundary) :
    HasFDerivAt limitPotential (linear (mirror x)) (x : Ambient) :=
  (hasStrictFDerivAt x).hasFDerivAt

theorem differentiableAt (x : Boundary) :
    DifferentiableAt ℝ limitPotential (x : Ambient) := (hasFDerivAt x).differentiableAt

theorem fderiv_eq (x : Boundary) :
    fderiv ℝ limitPotential (x : Ambient) = linear (mirror x) := (hasFDerivAt x).fderiv

theorem fderiv_apply (x : Boundary) (z : Ambient) :
    fderiv ℝ limitPotential (x : Ambient) z = -pairing z (mirror x) := by
  rw [fderiv_eq, linear_apply]

theorem continuous_fderiv :
    Continuous (fun x : Boundary => fderiv ℝ limitPotential (x : Ambient)) := by
  simp_rw [fderiv_eq]
  exact continuous_linear.comp mirror.continuous


/-- The supporting plane at a boundary point touches the boundary
only at that point. -/
theorem strict_support {x p : Boundary} (h : mirror x ≠ p) :
    dual p - pairing x p < limitPotential x :=
  (support x p).lt_of_ne fun he => h ((optimal_boundary x p).mp he.symm)

theorem strict_tangent {x z : Boundary} (hne : x ≠ z) :
    limitPotential x + fderiv ℝ limitPotential (x : Ambient) (⇑z - ⇑x) < limitPotential z := by
  have hu := strict_support (mirror.injective.ne hne.symm)
  have hx := (optimal_boundary x _).mpr rfl
  rw [fderiv_eq, map_sub, linear_apply, linear_apply]
  unfold optimal at hx
  linarith only [hx,hu]

theorem strict_monotone {x z : Boundary} (hne : x ≠ z) :
    linear (mirror x) (⇑z-⇑x) < linear (mirror z) (⇑z-⇑x) := by
  have h₁ := strict_tangent hne
  have h₂ := strict_tangent hne.symm
  rw [fderiv_eq, map_sub] at h₁ h₂
  rw [map_sub, map_sub]
  linarith only [h₁,h₂]

theorem support_affine (x z : Ambient) (p : Boundary) {a b : ℝ} (hs : a + b = 1) :
    dual p - pairing (a • x + b • z) p =
      a*(dual p - pairing x p) + b*(dual p - pairing z p) := by
  simp only [sub_eq_add_neg, ← linear_apply, map_add, map_smul, smul_eq_mul]
  linarith only [congrArg (fun t => t * dual p) hs]

theorem convex : ConvexOn ℝ Set.univ limitPotential := by
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ a b ha hb hs
  obtain ⟨p,hp⟩ := optimal_exists (a • x + b • z)
  unfold optimal at hp
  rw [hp, support_affine _ _ _ hs, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (support x p) ha)
    (mul_le_mul_of_nonneg_left (support z p) hb)

/-- Strict inequality on chords holds even when the chord passes through
the interior of the tetrahedron. -/
theorem strict_chord {x z : Boundary} (hne : x ≠ z) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hs : a + b = 1) :
    limitPotential (a • ⇑x + b • ⇑z) < a*limitPotential x + b*limitPotential z := by
  obtain ⟨p,hp⟩ := optimal_exists (a • ⇑x + b • ⇑z)
  unfold optimal at hp
  rw [hp, support_affine _ _ _ hs]
  by_cases hx : mirror x = p
  · have hz : mirror z ≠ p := hx ▸ mirror.injective.ne hne.symm
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (support x p) ha.le)
      (mul_lt_mul_of_pos_left (strict_support hz) hb)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strict_support hx) ha)
    (mul_le_mul_of_nonneg_left (support z p) hb.le)

theorem strict_facet (i : Fin 4) : StrictConvexOn ℝ (facetSet i) limitPotential := by
  refine ⟨convex_facetSet i, ?_⟩
  intro x hx z hz hne a b ha hb hs
  let p : Boundary := SimplexBoundary.mk x ⟨hx.1, i, hx.2⟩
  let q : Boundary := SimplexBoundary.mk z ⟨hz.1, i, hz.2⟩
  have hpq : p ≠ q := fun h => hne (congrArg (fun y : Boundary => ⇑y) h)
  exact strict_chord hpq ha hb hs

end K3.Derivative

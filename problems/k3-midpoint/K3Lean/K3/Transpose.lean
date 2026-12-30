import K3.Activate

/-! A direct transpose argument. Common contacts follow from equal volumes
and the convergence of a single grid average. No regularity is assumed. -/
open Posture MeasureTheory Filter Set
noncomputable section
namespace K3.Transpose
open Convergence K3.Localization
local instance transCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

def fullObj (z : Ambient) (x : Boundary) := pairing z x + limitPotential x

theorem full_min (z : Ambient) : ∃ x, ∀ y, fullObj z x ≤ fullObj z y := by
  have hc : Continuous (fullObj z) := (continuous_pairing z).add
    (potential_lipschitz.continuous.comp SimplexBoundary.continuous_coe)
  obtain ⟨x,-,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨x, fun y => hx (mem_univ y)⟩

def extDual (z : Ambient) := fullObj z (full_min z).choose

theorem ext_le (z : Ambient) (x : Boundary) : extDual z ≤ fullObj z x :=
  (full_min z).choose_spec x

theorem ext_cont : Continuous extDual := by
  suffices LipschitzWith 2 extDual from this.continuous
  apply lip_of_diff
  intro z w
  norm_num only [NNReal.coe_ofNat]
  have h := ext_le z (full_min w).choose
  refine (sub_le_sub h (le_refl (extDual w))).trans ?_
  change fullObj z (full_min w).choose - fullObj w (full_min w).choose ≤ 2 * dist z w
  rw [fullObj,fullObj,add_sub_add_right_eq_sub]
  exact pairing_left _ _ _

theorem exchange (x y : Boundary) : pairing x y = pairing y x := by
  simp only [pairing, mul_comm (x _) _]

theorem ext_eq (y : Boundary) : extDual y = dual y := by
  have e (x : Boundary) : fullObj y x = objective x y := by
    rw [fullObj, objective, exchange]
  refine le_antisymm (le_ciInf fun x => (ext_le y x).trans_eq (e x)) ?_
  rw [extDual,e]
  exact dual_le _ _

def score (z : Ambient) := -(extDual z + limitPotential z)

theorem score_cont : Continuous score := (ext_cont.add potential_lipschitz.continuous).neg

def both (x y : Boundary) :=
  (objective x y - dual y) + (objective y x - dual x)

theorem both_nonneg (x y : Boundary) : 0 ≤ both x y :=
  add_nonneg (sub_nonneg.mpr (dual_le _ _)) (sub_nonneg.mpr (dual_le _ _))

theorem both_cont (y : Boundary) : Continuous (fun x => both x y) :=
  ((objective_cont_left y).sub continuous_const).add
    ((objective_continuous.comp (continuous_const.prodMk continuous_id)).sub
      dual_lipschitz.continuous)

theorem best (y : Boundary) : ∃ x, ∀ z, both x y ≤ both z y := by
  obtain ⟨x,-,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty (both_cont y).continuousOn
  exact ⟨x, fun z => hx (mem_univ z)⟩

def gap₂ (y : Boundary) := both (best y).choose y

theorem gap₂_le (x y : Boundary) : gap₂ y ≤ both x y :=
  (best y).choose_spec x

theorem gap₂_cont : Continuous gap₂ := by
  suffices LipschitzWith 8 gap₂ from this.continuous
  apply lip_of_diff
  intro y z
  norm_num only [NNReal.coe_ofNat]
  let x := (best z).choose
  have h := gap₂_le x y
  change gap₂ y - both x z ≤ _
  have hd := dual_lipschitz.dist_le_mul y z
  have hv := potential_lipschitz.dist_le_mul y z
  norm_num only [Real.dist_eq, NNReal.coe_ofNat] at hd hv
  change _ ≤ 2 * dist y z at hv
  unfold both objective at *
  rw [exchange y x] at h
  rw [exchange z x]
  have hp : pairing x y - pairing x z ≤ 2 * dist y z :=
    simplex_diff x y z x.nonneg x.sum_eq_one
  linarith only [h, hp, (abs_le.mp hd).1,(abs_le.mp hv).2]

theorem balance (x y : Boundary) :
    both x y + score y = score x + 2 * (objective x y - dual y) := by
  rw [both, score, score, ext_eq, ext_eq, objective, objective, exchange]
  ring

def gridLaw (f : Ambient → ℝ) :=
  Tendsto (fun k => gridMean k f) atTop (nhds (∫ y : Boundary, f y ∂μ))

theorem gap₂_integral (hg : gridLaw score) : (∫ y, gap₂ y ∂μ) ≤ 0 := by
  have hi : Integrable gap₂ μ := Average.ci gap₂_cont
  have hj : Integrable (fun y : Boundary => score y) μ :=
    Average.ci (score_cont.comp SimplexBoundary.continuous_coe)
  apply le_of_forall_pos_le_add
  intro ε he
  have t : ∀ᶠ k in atTop, ∀ x, |V k x - limitPotential x| ≤ ε/8 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp V_uniform (ε/8) (by positivity)] with k hk
    intro x
    rw [← Real.dist_eq, dist_comm]
    exact (hk x).le
  have h : (∫ y, gap₂ y + score y - ε ∂μ) ≤ ∫ y : Boundary, score y ∂μ := by
    apply ge_of_tendsto hg
    filter_upwards [t,eventually_gt_atTop 0] with k hk hk0
    have : NeZero k := ⟨hk0.ne'⟩
    refine integral_le_gridMean k ((hi.add hj).sub (integrable_const ε)) score ?_
    intro a y hy
    have hu := cell_defect (v := weight) (ε := ε/8) (fun i => by rw [← V_grid i]; exact hk _)
      hk a y hy
    have H := balance (site a) y
    rw [coe_site] at H
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [hu, H, gap₂_le (site a) y]
  have hij : Integrable (fun y : Boundary => gap₂ y + score y) μ := hi.add hj
  rw [integral_sub hij (integrable_const ε), integral_add hi hj,
    integral_const, probReal_univ, one_smul] at h
  linarith only [h]

theorem both_contacts (hg : gridLaw score) (y : Boundary) :
    ∃ x : Boundary, (x,y) ∈ contact ∧ (y,x) ∈ contact := by
  have hz : gap₂ y = 0 := by
    by_contra h
    exact (gap₂_integral hg).not_gt (integral_pos_of_integrable_nonneg_nonzero
      gap₂_cont (Average.ci gap₂_cont) (fun z => both_nonneg _ _) h)
  let x := (best y).choose
  change both x y = 0 at hz
  unfold both at hz
  refine ⟨x, (contact_iff _ _).mpr ?_, (contact_iff _ _).mpr ?_⟩ <;>
    linarith only [hz, dual_le x y, dual_le y x]

end K3.Transpose

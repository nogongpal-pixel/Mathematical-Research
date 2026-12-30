import K3.Anchored

/-!
Uniform localization of the minimizing pairs of grid perturbations on the
tetrahedral boundary.  No uniqueness or smoothness of the continuous contact
relation is assumed.
-/
open Filter Posture Set
noncomputable section
namespace K3.Localization
open Convergence

variable {k : ℕ}

/-- A site interpreted as a point of the actual simplex boundary. -/
def site [NeZero k] (α : Point k) : Boundary :=
  SimplexBoundary.mk (coord α)
    ⟨⟨fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), coord_sum α⟩,
      α.exists_eq_zero.imp fun i hi => by simp [coord, hi]⟩

@[simp] theorem coe_site [NeZero k] (α : Point k) : ⇑(site α) = coord α := rfl

/-- Limit cost, its optimal value and the full set of global contacts. -/
def objective (x y : Boundary) : ℝ := pairing x y + limitPotential x

def dual (y : Boundary) : ℝ := ⨅ x : Boundary, objective x y

def contact : Set (Boundary × Boundary) :=
  {p | ∀ z : Boundary, objective p.1 p.2 ≤ objective z p.2}

theorem potential_lipschitz : LipschitzWith 2 limitPotential := by
  apply lip_of_diff
  intro x z
  have hd := (V_tendsto x).sub (V_tendsto z)
  norm_num only [NNReal.coe_ofNat]
  apply le_of_tendsto hd
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : NeZero k := ⟨hk.ne'⟩
  exact V_diff k x z

theorem objective_continuous :
    Continuous (fun p : Boundary × Boundary => objective p.1 p.2) := by
  apply Continuous.add
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((SimplexBoundary.continuous_apply_coe i).comp continuous_fst).mul
        ((SimplexBoundary.continuous_apply_coe i).comp continuous_snd))
  · exact potential_lipschitz.continuous.comp (SimplexBoundary.continuous_coe.comp continuous_fst)

theorem objective_cont_left (y : Boundary) : Continuous (fun x => objective x y) :=
  objective_continuous.comp (continuous_id.prodMk continuous_const)

theorem dual_le (x y : Boundary) : dual y ≤ objective x y :=
  ciInf_le (isCompact_range (objective_cont_left y)).bddBelow x

theorem dual_attain (y : Boundary) : ∃ x, objective x y = dual y := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (objective_cont_left y).continuousOn
  exact ⟨x, le_antisymm (le_ciInf fun z => hx (mem_univ z)) (dual_le x y)⟩

theorem contact_iff (x y : Boundary) : (x,y) ∈ contact ↔ objective x y = dual y :=
  ⟨fun h => le_antisymm (le_ciInf h) (dual_le x y), fun h z => h.le.trans (dual_le z y)⟩

theorem dual_lipschitz : LipschitzWith 2 dual := by
  apply lip_of_diff
  intro y z
  obtain ⟨x, hx⟩ := dual_attain z
  norm_num only [NNReal.coe_ofNat]
  have hd : objective x y - objective x z ≤ 2 * dist y z := by
    rw [objective, objective, add_sub_add_right_eq_sub]
    exact simplex_diff x y z x.nonneg x.sum_eq_one
  linarith only [hx, hd, dual_le x y]

theorem contact_closed : IsClosed contact := by
  rw [show contact = {p : Boundary × Boundary | objective p.1 p.2 = dual p.2} by
    ext p; exact contact_iff p.1 p.2]
  exact isClosed_eq objective_continuous (dual_lipschitz.continuous.comp continuous_snd)

/-- Exact contraction of the dual transformation in sup norm, valid at each
positive resolution even for off-grid competitors. -/
theorem U_error [NeZero k] {ε : ℝ} (h : ∀ x, |V k x - limitPotential x| ≤ ε)
    (y : Boundary) : |U k y - dual y| ≤ ε := by
  obtain ⟨z,hz⟩ := dual_attain y
  obtain ⟨α,hα⟩ := U_attain k y
  have ha := dual_le (site α) y
  rw [objective, coe_site] at ha
  rw [objective] at hz
  rw [← V_grid α] at hα
  exact abs_sub_le_iff.mpr ⟨by linarith only [hz, feasible k z y, (abs_le.mp (h z)).2],
    by linarith only [hα, ha, (abs_le.mp (h (coord α))).1]⟩

theorem U_uniform : TendstoUniformly U dual atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformly_iff.mp V_uniform (ε/2) (half_pos he),
    eventually_gt_atTop 0] with k hk hk0
  have : NeZero k := ⟨hk0.ne'⟩
  intro y
  rw [dist_comm, Real.dist_eq]
  refine (U_error (ε := ε/2) (fun x => ?_) y).trans_lt (half_lt_self he)
  rw [← Real.dist_eq, dist_comm]
  exact (hk x).le

/-- The conjugate in the opposite direction also recovers the uniform limit,
including its values off the simplex boundary. -/
theorem dual_conjugate (x : Ambient) :
    limitPotential x = ⨆ y : Boundary, dual y - pairing x y := by
  let b := ⨆ y : Boundary, dual y - pairing x y
  have hb (y : Boundary) : dual y - pairing x y ≤ b :=
    le_ciSup (isCompact_range (dual_lipschitz.continuous.sub (continuous_pairing x))).bddAbove y
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto (V_tendsto x)
    filter_upwards [Metric.tendstoUniformly_iff.mp U_uniform ε he] with k hk
    apply ciSup_le
    intro y
    have hy := hk y
    rw [Real.dist_eq] at hy
    change U k y - pairing x y ≤ b + ε
    linarith only [hb y, (abs_lt.mp hy).1]
  · apply ciSup_le
    intro y
    apply le_of_tendsto_of_tendsto ((U_uniform.tendsto_at y).sub tendsto_const_nhds) (V_tendsto x)
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : NeZero k := ⟨hk.ne'⟩
    exact le_V k x y

theorem contact_left (x : Boundary) : ∃ y, (x,y) ∈ contact := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (dual_lipschitz.continuous.sub (continuous_pairing x)).continuousOn
  refine ⟨y, (contact_iff x y).mpr (le_antisymm ?_ (dual_le x y))⟩
  have hu : limitPotential x ≤ dual y - pairing x y := by
    rw [dual_conjugate]
    exact ciSup_le (fun z => hy (mem_univ z))
  unfold objective
  linarith

theorem contact_right (y : Boundary) : ∃ x, (x,y) ∈ contact :=
  (dual_attain y).imp fun x hx => (contact_iff x y).mpr hx

/-- The complementary slackness defect of any perturbed minimizer is controlled
at fixed resolution, with no grid rounding of a continuum competitor. -/
theorem cell_defect [NeZero k] {v : Point k → ℝ} {ε η : ℝ}
    (hv : ∀ α, |v α - limitPotential (coord α)| ≤ ε)
    (hV : ∀ x, |V k x - limitPotential x| ≤ η)
    (α : Point k) (y : Boundary) (hy : y ∈ cell v α) :
    objective (site α) y - dual y ≤ 2 * (ε + η) := by
  obtain ⟨β,hβ⟩ := U_attain k y
  have hcomp : pairing (coord α) y + v α ≤ pairing (coord β) y + v β := by
    simpa only [pairing_coord] using hy β
  have hweight := hV (coord β)
  rw [V_grid] at hweight
  rw [objective, coe_site]
  linarith only [hcomp, hβ, (abs_le.mp (hv α)).1, (abs_le.mp (hv β)).2,
    (abs_le.mp hweight).1, (abs_le.mp (U_error hV y)).2]

/-- A fixed open buffer around the entire contact graph tolerates a strictly
positive complementary slackness error, uniformly over both coordinates. -/
theorem buffer {O : Set (Boundary × Boundary)} (ho : IsOpen O) (hc : contact ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Boundary, objective x y - dual y < δ → (x,y) ∈ O := by
  by_cases h : Oᶜ.Nonempty
  · obtain ⟨p, hp, hmin⟩ := ho.isClosed_compl.isCompact.exists_isMinOn h
      (objective_continuous.sub (dual_lipschitz.continuous.comp continuous_snd)).continuousOn
    have hpos : dual p.2 < objective p.1 p.2 :=
      lt_of_le_of_ne (dual_le _ _) (fun heq => hp (hc ((contact_iff p.1 p.2).mpr heq.symm)))
    refine ⟨_, sub_pos.mpr hpos, fun x y hxy => ?_⟩
    by_contra hno
    exact (not_lt_of_ge (hmin (show (x,y) ∈ Oᶜ from hno))) hxy
  · refine ⟨1, zero_lt_one, fun x y _ => ?_⟩
    by_contra hno
    exact h ⟨(x,y),hno⟩

/-- Localization of all winners in an arbitrary uniformly converging family.
The degree sequence may run through all degrees, the even degrees, or a sample. -/
theorem localize {D : ℕ → ℕ} (hD : Tendsto D atTop atTop) (v : ∀ n, Point (D n) → ℝ)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ α, |v n α - limitPotential (coord α)| < ε)
    {O : Set (Boundary × Boundary)} (ho : IsOpen O) (hc : contact ⊆ O) :
    ∀ᶠ n in atTop, ∀ [NeZero (D n)], ∀ α, ∀ y ∈ cell (v n) α, (site α, y) ∈ O := by
  obtain ⟨δ,hδ,hbuf⟩ := buffer ho hc
  have hε : 0 < δ / 5 := by positivity
  filter_upwards [hv _ hε, hD.eventually (Metric.tendstoUniformly_iff.mp V_uniform _ hε)]
    with n hn hV
  intro _ α y hy
  refine hbuf _ _ (lt_of_le_of_lt
    (cell_defect (fun β => (hn β).le) (η := δ / 5) (fun z => ?_) α y hy) ?_)
  · rw [← Real.dist_eq, dist_comm]
    exact (hV z).le
  · linarith only [hδ]

/-- Localization for the genuine equal-area weights. -/
theorem localize_weights {O : Set (Boundary × Boundary)} (ho : IsOpen O) (hc : contact ⊆ O) :
    ∀ᶠ k in atTop, ∀ [NeZero k], ∀ α : Point k, ∀ y ∈ cell weight α, (site α, y) ∈ O :=
  localize (D := id) tendsto_id (fun _ => weight) (fun _ he => weights_uniform he) ho hc

theorem localize_profiles (p : ∀ r, Anchored.Profile r) {C : ℝ}
    (hC : ∀ᶠ r in atTop, ∀ α, |(p r).χ α| ≤ C)
    {O : Set (Boundary × Boundary)} (ho : IsOpen O) (hc : contact ⊆ O) :
    ∀ᶠ r in atTop, ∀ α, ∀ y ∈ cell (p r).v α, (site α, y) ∈ O := by
  filter_upwards [localize (D := fun r => degree (sample r)) (degree_tendsto.comp sample_tendsto) (fun r => (p r).v)
    (fun _ he => Anchored.Profile.uniform p hC he) ho hc] with r hr
  exact hr

theorem dual_smul (σ : Equiv.Perm (Fin 4)) (y : Boundary) :
    dual (σ • y) = dual y :=
  tendsto_nhds_unique (U_uniform.tendsto_at (σ • y))
    ((U_uniform.tendsto_at y).congr fun k => (U_smul k σ y).symm)

theorem pairing_smul (σ : Equiv.Perm (Fin 4)) (x y : Boundary) :
    pairing (σ • x : Boundary) (σ • y) = pairing x y := by
  simp only [pairing, SimplexBoundary.smul_apply]
  congr 1
  exact Equiv.sum_comp σ⁻¹ fun i => x i * y i

theorem limit_smul (σ : Equiv.Perm (Fin 4)) (x : Boundary) :
    limitPotential (σ • x : Boundary) = limitPotential x := by
  have aux (τ : Equiv.Perm (Fin 4)) (z : Boundary) :
      limitPotential (τ • z : Boundary) ≤ limitPotential z := by
    rw [dual_conjugate]
    apply ciSup_le
    intro y
    have h := dual_le z (τ⁻¹ • y)
    rw [objective, dual_smul, ← pairing_smul τ z (τ⁻¹ • y), smul_inv_smul] at h
    exact sub_le_iff_le_add'.mpr h
  exact le_antisymm (aux σ x) (by simpa only [inv_smul_smul] using aux σ⁻¹ (σ • x))

theorem contact_smul (σ : Equiv.Perm (Fin 4)) {x y : Boundary} (h : (x,y) ∈ contact) :
    (σ • x, σ • y) ∈ contact := by
  rw [contact_iff, objective, pairing_smul, limit_smul, dual_smul]
  exact (contact_iff x y).mp h

def opposite : Boundary := SimplexBoundary.mk ![0,0,1/2,1/2]
  ⟨⟨by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_succ]⟩, ⟨0,rfl⟩⟩

theorem pairing_opposite (x : Ambient) : pairing x opposite = x 2 + x 3 := by
  simp only [pairing, opposite, Fin.sum_univ_succ]
  norm_num
  ring

def flip : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

theorem antipodal_pair_bound (x y : Boundary) :
    pairing x y + pairing (flip • x : Boundary) y ≤
      2 * (y 0 + y 1 + pairing x opposite) := by
  rw [pairing_opposite]
  norm_num [pairing, Fin.sum_univ_succ,
    show (Equiv.symm flip) 0 = 1 by decide, show (Equiv.symm flip) 1 = 0 by decide,
    show (Equiv.symm flip) 2 = 3 by decide, show (Equiv.symm flip) 3 = 2 by decide]
  have hx := x.sum_eq_one
  have hy := y.sum_eq_one
  norm_num [Fin.sum_univ_succ] at hx hy
  have h₁ := mul_le_mul_of_nonneg_right (show x 0 + x 1 ≤ 1 by
    linarith [x.nonneg 2, x.nonneg 3]) (add_nonneg (y.nonneg 0) (y.nonneg 1))
  have h₂ := mul_le_mul_of_nonneg_left (show y 2 + y 3 ≤ 1 by
    linarith [y.nonneg 0, y.nonneg 1]) (add_nonneg (x.nonneg 2) (x.nonneg 3))
  linarith only [h₁, h₂]

theorem site_smul [NeZero k] (σ : Equiv.Perm (Fin 4)) (α : Point k) :
    site (σ • α) = σ • site α := by
  apply SimplexBoundary.ext
  intro i
  simp [coord, Site.smul_apply, coe_site]

theorem mid_pair (n : ℕ) (y : Boundary) :
    pairing (coord (mid n)) y = y 0 + y 1 := by
  rw [pairing_coord]
  exact mid_cost n y

theorem mid_opp_pair (n : ℕ) : pairing (coord (mid n)) opposite = 0 := by
  rw [mid_pair]
  change (0:ℝ) + 0 = 0
  ring

/-- For any symmetric weights, if the midpoint ever wins then it wins at
the opposite midpoint. A single simultaneous pair of swaps suffices. -/
theorem mid_active_opposite (n : ℕ) {v : Point (degree n) → ℝ} (hs : Site.IsSymmetric v)
    (ha : (cell v (mid n)).Nonempty) : opposite ∈ cell v (mid n) := by
  obtain ⟨y,hy⟩ := ha
  have hy' (β : Point (degree n)) :
      y 0 + y 1 + v (mid n) ≤ pairing (site β) y + v β := by
    rw [coe_site, ← mid_pair n, pairing_coord, pairing_coord]
    exact hy β
  intro α
  have hσ := hy' (flip • α)
  rw [site_smul, hs flip α] at hσ
  rw [← pairing_coord, ← pairing_coord, mid_opp_pair, ← coe_site α]
  linarith only [antipodal_pair_bound (site α) y, hσ, hy' α]

theorem U_opposite (n : ℕ) : U (degree n) opposite = atMid n := by
  rw [U_cell _ _ (mid_active_opposite n weight_symmetric (cell_active _)), mid_opp_pair, zero_add]
  rfl

theorem dual_opposite : dual opposite = limitWeight :=
  tendsto_nhds_unique ((U_uniform.tendsto_at opposite).comp degree_tendsto)
    (midpoint_convergence.congr fun n => (U_opposite n).symm)

theorem mid_contact (n : ℕ) : (site (mid n), opposite) ∈ contact := by
  rw [contact_iff, objective, coe_site, mid_opp_pair, zero_add, limit_mid n, dual_opposite]

theorem dual_nonneg (y : Boundary) : 0 ≤ dual y := by
  apply ge_of_tendsto (U_uniform.tendsto_at y)
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : NeZero k := ⟨hk.ne'⟩
  exact U_nonneg k y

theorem center_contact (r : ℕ) :
    (site (center r), SimplexBoundary.vertex 3) ∈ contact := by
  apply (contact_iff _ _).mpr
  apply le_antisymm _ (dual_le _ _)
  apply le_trans _ (dual_nonneg _)
  rw [objective, coe_site, center_coord, limit_center]
  norm_num [faceCenter, pairing, Fin.sum_univ_succ, Pi.single_apply]

theorem swap_pairing (x y : Boundary) (i j : Fin 4) :
    pairing (Equiv.swap i j • x : Boundary) y - pairing x y =
      -2 * (x i - x j) * (y i - y j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp
    exact sub_self _
  rw [pairing, pairing, ← mul_sub, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]),
    Finset.sum_eq_zero fun l hl => ?_]
  · simp [Equiv.swap_inv]
    ring
  · simp only [Finset.mem_erase] at hl
    simp [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hl.2.1 hl.1]

theorem contact_order {x y : Boundary} (h : (x,y) ∈ contact) (i j : Fin 4) :
    (x i - x j) * (y i - y j) ≤ 0 := by
  have ht : objective x y ≤ objective (Equiv.swap i j • x) y := h _
  rw [objective, objective, limit_smul] at ht
  linarith only [ht, swap_pairing x y i j]

/-- Strict uniqueness at the opposite midpoint on every positive even grid.
Otherwise the entire true midpoint cell would tie with the rival. -/
theorem opposite_unique (n : ℕ) (α : Point (degree n)) (h : opposite ∈ cell weight α) :
    α = mid n := by
  by_contra hne
  have hb := h (mid n)
  rw [← pairing_coord, ← pairing_coord, mid_opp_pair, ← coe_site α] at hb
  have sub : cell weight (mid n) ⊆ cell weight α ∩ cell weight (mid n) := by
    intro y hy
    refine ⟨?_, hy⟩
    intro β
    apply le_trans _ (hy β)
    have hσ := hy (flip • α)
    rw [← pairing_coord, ← pairing_coord, mid_pair, ← coe_site (flip • α), site_smul,
      weight_symmetric] at hσ
    rw [← pairing_coord, ← pairing_coord, mid_pair, ← coe_site α]
    linarith only [hb, hσ, antipodal_pair_bound (site α) y]
  have hnull : μ (cell weight α ∩ cell weight (mid n)) = 0 := by
    rw [cell_scale, cell_scale]
    exact weight_noTies _ hne
  have hm := MeasureTheory.measure_mono_null sub hnull
  have hp : 0 < μ.real (cell weight (mid n)) := by rw [weight_volume]; positivity
  exact hp.ne' (by simp [MeasureTheory.Measure.real, hm])

end K3.Localization

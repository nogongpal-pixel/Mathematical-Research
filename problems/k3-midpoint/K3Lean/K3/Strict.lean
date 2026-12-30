import K3.FacetArea
import K3.Localization

/-! Two-sided bounds for the midpoint limit. A block of sites near face
centers gives the lower bound. A second block near a midpoint gives the
upper bound. Both estimates use the area of strips along the edges. -/

open Posture MeasureTheory Set Filter
noncomputable section
namespace K3.Strict
open FacetArea K3.Localization Convergence

local instance strictCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

/-- A single barycentric strip of width δ in the given face. -/
def strip (δ : ℝ) (a b : Fin 4) : Set Boundary := {y | y a = 0 ∧ y b ≤ δ}

def thin (δ : ℝ) : Set Boundary :=
  ⋃ a : Fin 4, ⋃ b ∈ Finset.univ.erase a, strip δ a b

theorem perm_pair {a b : Fin 4} (hne : b ≠ a) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = a ∧ σ 1 = b := by
  let τ := Equiv.swap 0 a
  have ha : τ 0 = a := Equiv.swap_apply_left _ _
  have hb : 0 ≠ τ.symm b := by
    intro h
    exact hne ((τ.symm_apply_eq.mp h.symm).trans ha)
  refine ⟨τ * Equiv.swap 1 (τ.symm b), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hb, ha]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

theorem strip_mass {δ : ℝ} (hd : 0 ≤ δ) {a b : Fin 4} (hne : b ≠ a) :
    μ.real (strip δ a b) ≤ δ / 2 := by
  obtain ⟨σ,ha,hb⟩ := perm_pair hne
  have hs : strip δ a b ⊆ SimplexBoundary.facet (σ 0) := by
    rw [ha]
    exact fun _ h => h.1
  have sub : coords σ '' strip δ a b ⊆ Icc (0 : Plane) ![δ,1] := by
    rintro _ ⟨y,hy,rfl⟩
    constructor
    · intro i
      fin_cases i
      · exact y.nonneg _
      · exact y.nonneg _
    · intro i
      fin_cases i
      · change y (σ 1) ≤ δ
        rw [hb]
        exact hy.2
      · exact y.le_one _
  have h := measureReal_mono (μ := volume) sub measure_Icc_lt_top.ne
  have hv : volume.real (Icc (0 : Plane) ![δ,1]) = δ := by
    rw [Measure.real, Real.volume_Icc_pi, Fin.prod_univ_two]
    simp [ENNReal.toReal_ofReal hd]
  rw [measure_coords σ hs, hv] at h
  linarith only [h]

theorem thin_mass {δ : ℝ} (hd : 0 ≤ δ) : μ.real (thin δ) ≤ 6*δ := by
  unfold thin
  apply (measureReal_iUnion_fintype_le _).trans
  calc
    _ ≤ ∑ _ : Fin 4, (3 : ℝ) * (δ/2) := by
      refine Finset.sum_le_sum fun a _ => ?_
      apply (measureReal_biUnion_finset_le _ _).trans
      refine (Finset.sum_le_card_nsmul _ _ (δ/2)
        (fun i hi => strip_mass hd (Finset.mem_erase.mp hi).1)).trans_eq ?_
      simp [Finset.card_erase_of_mem]
    _ = _ := by simp; ring

theorem midpoint_competitor (n : ℕ) (y : Boundary) {a b : Fin 4} (hne : b ≠ a) :
    U (degree n) y ≤ y a + y b + atMid n := by
  obtain ⟨σ,ha,hb⟩ := perm_pair hne
  have h := U_le (mid n) (σ⁻¹ • y)
  rw [U_smul, mid_pair, SimplexBoundary.smul_apply, SimplexBoundary.smul_apply, inv_inv,
    ha, hb] at h
  exact h

theorem split_pair {a b : Fin 4} {y : Boundary} (ha : y a = 0)
    (hb : ∀ j, j ≠ a → y b ≤ y j) (x : Boundary) :
    2*(1-x a)*y b ≤ pairing x y := by
  have hm : ∑ j ∈ Finset.univ.erase a, x j*y b ≤ ∑ j ∈ Finset.univ.erase a, x j*y j :=
    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hb j (Finset.mem_erase.mp hj).1) (x.nonneg j)
  rw [← Finset.sum_mul, Finset.sum_erase_eq_sub (Finset.mem_univ a), x.sum_eq_one,
    Finset.sum_erase_eq_sub (Finset.mem_univ a), ha, mul_zero, sub_zero] at hm
  unfold pairing
  linarith only [hm]

theorem cell_thin {n : ℕ} {α : Point (degree n)}
    (hα : ∀ i, coord α i ≤ 4/9) : cell weight α ⊆ thin (9 * atMid n) := by
  intro y hy
  obtain ⟨a,ha⟩ := y.exists_eq_zero
  have hn : (Finset.univ.erase a).Nonempty := by
    apply Finset.card_pos.mp
    simp [Finset.card_erase_of_mem]
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image _ y hn
  refine mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr ⟨b,hb,ha,?_⟩⟩
  have hu := midpoint_competitor n y (Finset.mem_erase.mp hb).1
  rw [U_cell α y hy,ha] at hu
  have hl := split_pair ha (b := b)
    (fun j hj => hmin j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)) (site α)
  rw [coe_site] at hl
  linarith only [hl,hu,(weight_spec _).2.1 α,mul_le_mul_of_nonneg_right (hα a) (y.nonneg b)]

variable {m : ℕ}

/-- Centers at degree 18m obtained by reflecting the degree 6m sites
in a chosen face. Away from its zero, every coordinate lies between
2m and 8m, so the selected face can be recovered. -/
def face (α : Point (6*m)) : Fin 4 := Classical.choose α.exists_eq_zero

theorem face_zero (α : Point (6*m)) : α (face α) = 0 :=
  Classical.choose_spec α.exists_eq_zero

def reflected (α : Point (6*m)) (j : Fin 4) : ℕ :=
  if j = face α then 0 else 8*m - α j

def index (m : ℕ) := 9*m - 1

variable [NeZero m]

theorem index_degree (m : ℕ) [NeZero m] : degree (index m) = 18*m := by
  have := NeZero.pos m
  unfold index degree
  omega

theorem reflected_sum (α : Point (6*m)) : ∑ j, reflected α j = degree (index m) := by
  have h (j : Fin 4) : reflected α j + α j = if j = face α then 0 else 8*m := by
    by_cases he : j = face α
    · simp [reflected,he,face_zero]
    · simp [reflected,he,Nat.sub_add_cancel (show α j ≤ 8*m from
        (α.apply_le j).trans (by omega))]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => h j)
  have hf : (∑ j : Fin 4, if j = face α then 0 else 8*m) = 24*m := by
    generalize face α = f
    fin_cases f <;> norm_num [Fin.sum_univ_four] <;> omega
  rw [Finset.sum_add_distrib, α.sum_eq, hf] at hs
  rw [index_degree]
  omega

def centerSite (α : Point (6*m)) : Point (degree (index m)) :=
  Site.mk (reflected α) (mem_sites.mpr ⟨reflected_sum α,face α,by simp [reflected]⟩)

theorem recover (α : Point (6*m)) (i : Fin 4) :
    α i = if centerSite α i = 0 then 0 else 8*m - centerSite α i := by
  have := NeZero.pos m
  have := α.apply_le i
  by_cases he : i = face α
  · simp [centerSite,reflected,he,face_zero]
  · simp only [centerSite,Site.coe_mk,reflected,ite_eq_right he]
    split <;> omega

theorem centerSite_inj : Function.Injective (centerSite (m := m)) := by
  intro α β h
  apply Site.ext
  intro i
  rw [recover α i, recover β i, h]

theorem centerSite_max (α : Point (6*m)) (i : Fin 4) : coord (centerSite α) i ≤ 4/9 := by
  have h : centerSite α i ≤ 8*m := by
    simp only [centerSite, Site.coe_mk, reflected]
    split <;> omega
  have hc : (centerSite α i : ℝ) ≤ 8*m := by exact_mod_cast h
  unfold coord
  rw [div_le_iff₀ (show (0 : ℝ) < degree (index m) from scale_pos (index m))]
  have hd : (degree (index m) : ℝ) = 18 * m := by exact_mod_cast index_degree m
  rw [hd]
  linarith only [hc]

/-- A family of distinct sites whose cells fit in S forces the stated mass. -/
theorem mass_of_embedding {k : ℕ} [NeZero k] {ι : Type} [Fintype ι]
    (e : ι ↪ Point k) (S : Set Boundary) (h : ∀ α, cell weight (e α) ⊆ S) :
    (Fintype.card ι : ℝ) * (1/(2*(k:ℝ)^2 + 2)) ≤ μ.real S := by
  let g (β : Point k) := μ.real (cell weight β ∩ S)
  have hsub : ∑ α, g (e α) ≤ μ.real S := by
    rw [← cell_sum_on (weight_noTies k), ← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => measureReal_nonneg)
  have he (α : ι) : g (e α) = 1/(2*(k:ℝ)^2 + 2) := by
    unfold g
    rw [inter_eq_self_of_subset_left (h α), weight_volume]
  simpa only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hsub

theorem block_mass (m : ℕ) [NeZero m] :
    1/9 ≤ μ.real (thin (9 * atMid (index m))) := by
  let e : Point (6*m) ↪ Point (degree (index m)) := ⟨centerSite,centerSite_inj⟩
  apply le_trans _ (mass_of_embedding e _ (fun α => cell_thin (centerSite_max α)))
  rw [card_points, index_degree]
  push_cast
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

theorem sampled_bound (m : ℕ) [NeZero m] : 1/486 ≤ atMid (index m) := by
  have hp : 0 ≤ atMid (index m) := (weight_spec _).2.1 _
  have hm := (block_mass m).trans (thin_mass (mul_nonneg (by norm_num) hp))
  linarith only [hm]

theorem index_tendsto : Tendsto index atTop atTop :=
  tendsto_atTop_mono (f := id) (fun m => by unfold id index; omega) tendsto_id

/-- The two balanced face centers give two upper supporting planes. -/
theorem upper_support (m : ℕ) [NeZero m] (y : Boundary) :
    U (degree (index m)) y ≤ 2/3*(1-y 3) ∧
    U (degree (index m)) y ≤ 2/3*(1-y 2) := by
  let c : Point (degree (index m)) := Site.mk ![6*m,6*m,6*m,0]
    (mem_sites.mpr ⟨by rw [index_degree]; simp [Fin.sum_univ_four]; omega,⟨3,rfl⟩⟩)
  have hc : weight c = 0 := by
    apply weight_zero.mpr
    refine ⟨3,rfl,?_⟩
    intro i j hi hj
    have he (r : Fin 4) (hr : r ≠ 3) : c r = 6*m := by
      fin_cases r <;> first | rfl | exact (hr rfl).elim
    rw [he i hi,he j hj]
    omega
  have hu (z : Boundary) : U (degree (index m)) z ≤ 2/3*(1-z 3) := by
    apply (U_le c z).trans
    rw [hc,add_zero]
    have ec : coord c = faceCenter := by
      funext i
      unfold coord
      have hd : (degree (index m) : ℝ) = 18 * m := by exact_mod_cast index_degree m
      rw [hd]
      have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
      fin_cases i <;> norm_num [faceCenter,c] <;> field_simp <;> ring
    rw [ec]
    have hs := z.sum_eq_one
    norm_num [pairing,faceCenter,Fin.sum_univ_four] at hs ⊢
    linarith only [hs]
  have h := hu (Equiv.swap (2:Fin 4) 3 • y)
  rw [U_smul,SimplexBoundary.smul_apply,Equiv.swap_inv,Equiv.swap_apply_right] at h
  exact ⟨hu y,h⟩

theorem upper_relax (m : ℕ) [NeZero m] : atMid (index m) ≤ 1/3 := by
  have h := (upper_support m opposite).1
  rw [U_opposite] at h
  change _ ≤ (2:ℝ)/3*(1-1/2) at h
  linarith only [h]

theorem upper_cell {α : Point (degree (index m))}
    (h0 : 7/18 ≤ coord α 0) (h1 : 7/18 ≤ coord α 1)
    (h2 : coord α 2 ≤ 2/9) (h3 : coord α 3 = 0) :
    cell weight α ⊆ thin (9/2 * (1/3 - atMid (index m))) := by
  intro y hy
  have hw := U_le α opposite
  rw [U_opposite,pairing_opposite,h3,add_zero] at hw
  have hs := y.sum_eq_one
  rw [Fin.sum_univ_four] at hs
  have hl : atMid (index m) + 5/9*(y 0+y 1) + coord α 2 * (y 2-y 3) ≤
      U (degree (index m)) y := by
    rw [U_cell α y hy,pairing,Fin.sum_univ_four,h3]
    linarith only [hw,congrArg (coord α 2 * ·) hs,
      mul_le_mul_of_nonneg_right h0 (y.nonneg 0),mul_le_mul_of_nonneg_right h1 (y.nonneg 1),
      mul_le_mul_of_nonneg_right h2 (add_nonneg (y.nonneg 0) (y.nonneg 1))]
  have hb : y 0 + y 1 ≤ 9/2 * (1/3 - atMid (index m)) := by
    rcases le_total (y 2) (y 3) with h|h
    · linarith only [hs,hl,(upper_support m y).1,h,
        mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h)]
    · have hp : 0 ≤ coord α 2 := (site α).nonneg 2
      linarith only [hs,hl,(upper_support m y).2,h,mul_nonneg hp (sub_nonneg.mpr h)]
  obtain ⟨a,ha⟩ := y.exists_eq_zero
  refine mem_iUnion.mpr ⟨a,mem_iUnion₂.mpr ?_⟩
  by_cases h : a = 0
  · exact ⟨1,by simp [h],ha,by linarith only [hb,y.nonneg 0]⟩
  · exact ⟨0,by simp [Ne.symm h],ha,by linarith only [hb,y.nonneg 1]⟩

def nearMid (u : Fin (2*m) × Fin (2*m)) : Point (degree (index m)) :=
  Site.mk ![7*m+u.1,7*m+u.2,4*m-u.1-u.2,0] (mem_sites.mpr
    ⟨by rw [index_degree]; simp [Fin.sum_univ_four]; omega,⟨3,rfl⟩⟩)

theorem nearMid_inj : Function.Injective (nearMid (m := m)) := by
  rintro ⟨i,j⟩ ⟨p,q⟩ h
  have h0 := congrArg (fun x : Point (degree (index m)) => x 0) h
  have h1 := congrArg (fun x : Point (degree (index m)) => x 1) h
  simp [nearMid] at h0 h1
  exact Prod.ext (Fin.ext h0) (Fin.ext h1)

theorem nearMid_thin (u : Fin (2*m) × Fin (2*m)) :
    cell weight (nearMid u) ⊆ thin (9/2 * (1/3 - atMid (index m))) := by
  have hd : (degree (index m) : ℝ) = 18*m := by exact_mod_cast index_degree m
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h : (((4*m-u.1-u.2 : ℕ)) : ℝ) ≤ 4*m := by exact_mod_cast
    (show (4*m-u.1-u.2 : ℕ) ≤ 4*m by omega)
  apply upper_cell
  all_goals norm_num [nearMid,coord,hd]
  all_goals field_simp
  all_goals linarith [Nat.cast_nonneg (α := ℝ) u.1.val,Nat.cast_nonneg (α := ℝ) u.2.val]

theorem upper_mass (m : ℕ) [NeZero m] :
    2/325 ≤ μ.real (thin (9/2 * (1/3 - atMid (index m)))) := by
  let e : (Fin (2*m) × Fin (2*m)) ↪ Point (degree (index m)) := ⟨nearMid,nearMid_inj⟩
  apply le_trans _ (mass_of_embedding e _ nearMid_thin)
  rw [Fintype.card_prod,Fintype.card_fin,index_degree]
  push_cast
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  nlinarith only [hm]

theorem sampled_upper (m : ℕ) [NeZero m] : atMid (index m) ≤ 1/3 - 2/8775 := by
  have hp : 0 ≤ 1/3 - atMid (index m) := sub_nonneg.mpr (upper_relax m)
  have hm := (upper_mass m).trans (thin_mass (mul_nonneg (by norm_num) hp))
  linarith only [hm]

end K3.Strict

namespace K3

theorem limitWeight_lower : 1/486 ≤ limitWeight := by
  apply ge_of_tendsto (midpoint_convergence.comp Strict.index_tendsto)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact Strict.sampled_bound m

theorem limitWeight_pos : 0 < limitWeight :=
  lt_of_lt_of_le (by norm_num) limitWeight_lower

theorem limitWeight_upper : limitWeight ≤ 1/3 - 2/8775 := by
  apply le_of_tendsto (midpoint_convergence.comp Strict.index_tendsto)
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact Strict.sampled_upper m

theorem limitWeight_lt_third : limitWeight < 1/3 :=
  lt_of_le_of_lt limitWeight_upper (by norm_num)

end K3

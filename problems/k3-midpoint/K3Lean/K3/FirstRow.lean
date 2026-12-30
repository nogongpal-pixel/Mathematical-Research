import K3.Chart

/-! On the inward median from the midpoint, the discrete conjugate
is exactly affine at least as far as the first grid row. The slope
is obtained from a finite maximum, rather than a regularity assumption
on the combinatorics of the Laguerre cells. -/
open Posture Set
noncomputable section
namespace K3.FirstRow
open K3.Localization Convergence

variable {n : ℕ} {α : Point (degree n)} {L : ℝ}

def score (α : Point (degree n)) := (atMid n - weight α) / coord α 2

def eligible (α : Point (degree n)) := coord α 3 = 0 ∧ 0 < coord α 2

theorem split_weight (ha : eligible α) :
    weight α = atMid n - score α * coord α 2 := by
  rw [score,div_mul_cancel₀ _ ha.2.ne',sub_sub_cancel]

theorem score_lt (ha : eligible α) : score α < 1 := by
  apply (div_lt_one ha.2).mpr
  have h := U_le α opposite
  rw [U_opposite,pairing_opposite,ha.1,add_zero] at h
  apply lt_of_le_of_ne (by linarith only [h])
  intro he
  have hw : opposite ∈ cell weight α := by
    intro β
    rw [← pairing_coord,← pairing_coord,pairing_opposite,ha.1]
    have hb := U_le β opposite
    rw [U_opposite] at hb
    linarith only [he,hb]
  have hp := ha.2
  rw [opposite_unique n α hw,mid_coord] at hp
  exact lt_irrefl (0:ℝ) hp

theorem maximizing (r : ℕ) :
    ∃ α : Point (degree (sample r)), eligible α ∧ 0 < score α ∧
      ∀ β : Point (degree (sample r)), eligible β → score β ≤ score α := by
  classical
  have hc : eligible (center r) := by
    unfold eligible
    rw [center_coord]
    norm_num [faceCenter]
  let s := Finset.univ.filter (eligible (n := sample r))
  have hs {β : Point (degree (sample r))} : β ∈ s ↔ eligible β := by simp [s]
  obtain ⟨α,ha,hm⟩ := s.exists_max_image score ⟨center r,hs.mpr hc⟩
  refine ⟨α,hs.mp ha,lt_of_lt_of_le ?_ (hm (center r) (hs.mpr hc)), fun β h => hm β (hs.mpr h)⟩
  rw [score,center_zero,sub_zero]
  apply div_pos _ hc.2
  apply atMid_pos
  have hp : 0 < 2^r := by positivity
  unfold sample
  omega

def target (hp : 0 ≤ L) (hl : L ≤ 1) : Boundary :=
  SimplexBoundary.mk ![0,0,L/2,1-L/2]
    ⟨⟨by intro i; fin_cases i <;> norm_num <;> linarith,
       by norm_num [Fin.sum_univ_four]⟩,⟨0,rfl⟩⟩

variable (hp : 0 ≤ L) (hl : L ≤ 1)

@[simp] theorem coe_target : (target hp hl : Ambient) = ![0,0,L/2,1-L/2] := rfl

theorem max_target (i : Fin 4) : target hp hl i ≤ target hp hl 3 := by
  fin_cases i <;> norm_num <;> linarith

theorem pairing_target (x : Ambient) :
    pairing x (target hp hl) = L*x 2 + (2-L)*x 3 := by
  norm_num [pairing,Fin.sum_univ_four]
  ring

/-- Moving an omitted coordinate to the largest component of the
target gives a competitor in face 3, with no larger weighted cost. -/
theorem fold (β : Point (degree n)) :
    ∃ γ : Point (degree n), coord γ 3 = 0 ∧
      pairing (coord γ) (target hp hl) + weight γ ≤
        pairing (coord β) (target hp hl) + weight β := by
  obtain ⟨i,hi⟩ := β.exists_eq_zero
  refine ⟨Equiv.swap 3 i • β,?_,?_⟩
  · simp [coord,hi]
  rw [weight_symmetric,← coe_site,site_smul,← coe_site β]
  apply add_le_add_left
  have hz : site β i = 0 := by simp [coord,hi]
  have hn := mul_nonneg ((site β).nonneg 3) (sub_nonneg.mpr (max_target hp hl i))
  have h := swap_pairing (site β) (target hp hl) 3 i
  rw [hz] at h
  linarith only [hn,h]

theorem target_support (hm : ∀ β : Point (degree n), eligible β → score β ≤ L) :
    U (degree n) (target hp hl) = atMid n := by
  apply le_antisymm
  · apply (U_le (mid n) _).trans
    rw [mid_pair]
    change (0:ℝ)+0+atMid n ≤ atMid n
    simp
  obtain ⟨β,hb⟩ := U_attain (degree n) (target hp hl)
  obtain ⟨γ,hγ,hg⟩ := fold hp hl β
  rw [hb]
  apply le_trans _ hg
  rw [pairing_target,hγ,mul_zero,add_zero]
  rcases lt_or_eq_of_le ((site γ).nonneg 2) with h|h
  · have hs := (div_le_iff₀ h).mp (hm γ ⟨hγ,h⟩)
    rw [coe_site] at hs
    linarith only [hs]
  · have hu := U_le γ opposite
    rw [U_opposite,pairing_opposite,hγ] at hu
    rw [coe_site] at h
    linarith only [hu,h,congrArg (L * ·) h]

theorem median_pair (u : ℝ) (z : Boundary) :
    pairing (Chart.bary u 0) z = (1-u)*(z 0 + z 1) + 2*u*z 2 := by
  norm_num [Chart.bary,pairing,Fin.sum_univ_four]
  ring

theorem endpoint_bound (ha : eligible α) (z : Boundary) :
    U (degree n) z ≤ (1-coord α 2)*(z 0+z 1) + 2*coord α 2*z 2 + weight α := by
  have hb := U_le (Equiv.swap (0:Fin 4) 1 • α) z
  rw [weight_symmetric,← coe_site,site_smul] at hb
  have hs := swap_pairing (site α) z 0 1
  rw [coe_site α] at hs
  have h := U_le α z
  have he : pairing (coord α) z =
      2*(coord α 0*z 0 + coord α 1*z 1 + coord α 2*z 2) := by
    rw [pairing,Fin.sum_univ_four,ha.1,zero_mul,add_zero]
  have ht := coord_sum α
  rw [Fin.sum_univ_four,ha.1,add_zero] at ht
  linarith only [h,hb,hs,he,congrArg (· * (z 0 + z 1)) ht]

theorem median_upper (ha : eligible α) {u : ℝ} (hu : u ∈ Icc 0 (coord α 2)) :
    V (degree n) (Chart.bary u 0) ≤ atMid n - score α * u := by
  apply ciSup_le
  intro z
  have h₁ := U_le (mid n) z
  rw [mid_pair] at h₁
  change U (degree n) z ≤ z 0+z 1 + atMid n at h₁
  have h₂ := endpoint_bound ha z
  rw [split_weight ha] at h₂
  rw [median_pair]
  apply le_of_mul_le_mul_left _ ha.2
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left h₂ hu.1]

include hp hl in
theorem median_lower (hm : ∀ β : Point (degree n), eligible β → score β ≤ L) (u : ℝ) :
    atMid n - L*u ≤ V (degree n) (Chart.bary u 0) := by
  apply le_trans _ (le_V _ _ (target hp hl))
  rw [target_support hp hl hm,median_pair]
  change _ ≤ _ - ((1-u)*(0+0)+2*u*(L/2))
  exact le_of_eq (by ring)

theorem mesh_le (ha : eligible α) : mesh n ≤ coord α 2 := by
  have hn : 0 < α 2 := by
    by_contra! h
    have hz := ha.2
    rw [coord,Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_div] at hz
    exact lt_irrefl _ hz
  rw [mesh,scale,coord,← one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)

theorem affine_strict (r : ℕ) :
    ∃ L : ℝ, 0 < L ∧ L < 1 ∧ ∀ u ∈ Icc (0:ℝ) (mesh (sample r)),
      V (degree (sample r)) (Chart.bary u 0) = atMid (sample r) - L*u := by
  obtain ⟨α,ha,hp,hm⟩ := maximizing r
  refine ⟨score α,hp,score_lt ha,fun u hu => le_antisymm
    (median_upper ha ⟨hu.1,hu.2.trans (mesh_le ha)⟩)
    (median_lower hp.le (score_lt ha).le hm u)⟩

theorem affine_bound (r : ℕ) :
    ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ ∀ u ∈ Icc (0:ℝ) (mesh (sample r)),
      V (degree (sample r)) (Chart.bary u 0) = atMid (sample r) - L*u := by
  obtain ⟨L,hp,hl,h⟩ := affine_strict r
  exact ⟨L,hp,hl.le,h⟩

theorem affine (r : ℕ) :
    ∃ L : ℝ, ∀ u ∈ Icc (0:ℝ) (mesh (sample r)),
      V (degree (sample r)) (Chart.bary u 0) = atMid (sample r) - L*u := by
  obtain ⟨L,_,_,h⟩ := affine_strict r
  exact ⟨L,h⟩

end K3.FirstRow

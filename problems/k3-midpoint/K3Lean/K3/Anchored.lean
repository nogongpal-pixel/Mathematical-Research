import K3.Convergence

/-! Symmetric comparison weights on the actual sample grids.
The normalization at the balanced center and the midpoint is imposed here.
Residual and flow estimates are separate obligations. -/
open Posture Filter
noncomputable section
namespace K3
namespace Convergence

theorem U_smul (k : ℕ) (σ : Equiv.Perm (Fin 4)) (y : Boundary) :
    U k (σ • y) = U k y := by
  have aux (τ : Equiv.Perm (Fin 4)) (z : Boundary) : U k (τ • z) ≤ U k z := by
    obtain ⟨α, ha⟩ := U_attain k z
    rw [ha]
    exact (U_le (τ • α) (τ • z)).trans_eq
      (by rw [pairing_coord, cost_smul, weight_symmetric, pairing_coord])
  exact le_antisymm (aux σ y) (by simpa only [inv_smul_smul] using aux σ⁻¹ (σ • y))

theorem V_smul (k m : ℕ) [NeZero k] (σ : Equiv.Perm (Fin 4)) (α : Point m) :
    V k (coord (σ • α)) = V k (coord α) := by
  have aux (τ : Equiv.Perm (Fin 4)) (β : Point m) :
      V k (coord (τ • β)) ≤ V k (coord β) := by
    apply ciSup_le
    intro y
    have u := le_V k (coord β) (τ⁻¹ • y)
    rw [U_smul, pairing_coord, ← cost_smul τ β (τ⁻¹ • y), smul_inv_smul] at u
    rw [pairing_coord]
    exact u
  exact le_antisymm (aux σ α) (by simpa only [inv_smul_smul] using aux σ⁻¹ (σ • α))

theorem limit_symmetric (k : ℕ) :
    Site.IsSymmetric (fun α : Point k => limitPotential (coord α)) := by
  intro σ α
  apply tendsto_nhds_unique (V_tendsto (coord (σ • α)))
  apply (V_tendsto (coord α)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact (V_smul m k σ α).symm

def faceCenter : Ambient := ![1/3,1/3,1/3,0]

theorem center_coord (r : ℕ) : coord (center r) = faceCenter := by
  funext i
  change ((![2*2^r,2*2^r,2*2^r,0] i : ℕ) : ℝ) / degree (sample r) = faceCenter i
  rw [degree_sample]
  fin_cases i <;> simp [faceCenter] <;> field_simp <;> norm_num

theorem limit_center : limitPotential faceCenter = 0 := by
  have h := (V_tendsto faceCenter).comp (degree_tendsto.comp sample_tendsto)
  refine tendsto_nhds_unique h ((tendsto_const_nhds (x := (0:ℝ))).congr (fun r => ?_))
  change 0 = V (degree (sample r)) faceCenter
  rw [← center_coord r, V_grid, center_zero]

theorem limit_mid (n : ℕ) : limitPotential (coord (mid n)) = limitWeight := by
  rw [mid_coord, identify]

end Convergence
open Convergence
namespace Anchored

abbrev SiteR (r : ℕ) := Point (degree (sample r))

/-- The profile describes the shape of the correction in full-cost units. -/
structure Profile (r : ℕ) where
  χ : SiteR r → ℝ
  symm : Site.IsSymmetric χ
  at_mid : χ (mid (sample r)) = 1
  at_center : χ (center r) = 0

variable {r : ℕ}

def amplitude (r : ℕ) : ℝ := 2 * Green.value (mesh (sample r))

theorem amplitude_tendsto : Tendsto amplitude atTop (nhds 0) := by
  have h := sample_green_limit.mul (log_over_square.comp sample_tendsto)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [sampleScale_tendsto.eventually (eventually_gt_atTop 1)] with r hr
  have hlog := Real.log_pos hr
  have hp : 0 < sampleScale r := zero_lt_one.trans hr
  change greenRate r * (Real.log (scale (sample r)) / scale (sample r) ^ 2) = amplitude r
  rw [show scale (sample r) = sampleScale r from scale_sample r, greenRate, amplitude]
  field_simp

namespace Profile

def v (p : Profile r) (α : SiteR r) : ℝ :=
  limitPotential (coord α) + amplitude r * p.χ α

theorem symmetric (p : Profile r) : Site.IsSymmetric p.v := by
  intro σ α
  rw [v, v, p.symm σ α]
  exact congrArg (· + amplitude r * p.χ α) (limit_symmetric _ σ α)

theorem ties (p : Profile r) : NoTies p.v := noTies_of_symmetric p.symmetric

theorem value (p : Profile r) :
    p.v (mid (sample r)) = limitWeight + 2 * Green.value (mesh (sample r)) := by
  rw [v, limit_mid, p.at_mid, mul_one, amplitude]

theorem anchor (p : Profile r) : p.v (center r) = 0 := by
  rw [v, center_coord, limit_center, p.at_center, mul_zero, zero_add]

theorem corrected (p : Profile r) (α : SiteR r) :
    |p.v α - limitPotential (coord α)| = |amplitude r| * |p.χ α| := by
  rw [v, add_sub_cancel_left, abs_mul]

theorem uniform (p : ∀ r, Profile r) {C : ℝ}
    (hC : ∀ᶠ r in atTop, ∀ α, |(p r).χ α| ≤ C) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ α, |(p r).v α - limitPotential (coord α)| < ε := by
  have h := amplitude_tendsto.abs.mul (tendsto_const_nhds (x := C))
  rw [abs_zero, zero_mul] at h
  filter_upwards [hC, h.eventually (gt_mem_nhds he)] with r hr hs
  intro α
  rw [corrected]
  exact (mul_le_mul_of_nonneg_left (hr α) (abs_nonneg _)).trans_lt hs

end Profile

/-- Orbit of the six midpoints in the current grid. -/
def isMid (α : SiteR r) : Prop := ∃ σ : Equiv.Perm (Fin 4), σ • mid (sample r) = α

theorem isMid_smul (σ : Equiv.Perm (Fin 4)) (α : SiteR r) :
    isMid (σ • α) ↔ isMid α := by
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨σ⁻¹ * τ, by rw [mul_smul, hτ, inv_smul_smul]⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨σ * τ, mul_smul _ _ _⟩

theorem mid_mem (r : ℕ) : isMid (mid (sample r)) := ⟨1, one_smul _ _⟩

theorem center_not_mid (r : ℕ) : ¬isMid (center r) := by
  rintro ⟨σ, he⟩
  have hp : 0 < 2^r := Nat.pow_pos (by decide)
  have hn : 0 < sample r := by unfold sample; omega
  have h : weight (mid (sample r)) = 0 :=
    (weight_symmetric σ _).symm.trans ((congrArg weight he).trans (center_zero r))
  exact (atMid_pos hn).ne' h

open scoped Classical in
/-- An explicit profile, supported on the orbit only. -/
def simple (r : ℕ) : Profile r where
  χ α := if isMid α then 1 else 0
  symm := by
    intro σ α
    simp only [isMid_smul]
  at_mid := ite_eq_left (mid_mem r)
  at_center := ite_eq_right (center_not_mid r)

theorem simple_bound (r : ℕ) (α : SiteR r) : |(simple r).χ α| ≤ 1 := by
  simp only [simple]
  split <;> simp

theorem simple_off {α : SiteR r} (h : ¬isMid α) :
    (simple r).v α = limitPotential (coord α) := by
  simp [Profile.v, simple, h]

theorem simple_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r in atTop, ∀ α, |(simple r).v α - limitPotential (coord α)| < ε :=
  Profile.uniform simple (Eventually.of_forall simple_bound) he


theorem amplitude_neg (r : ℕ) : amplitude r < 0 := by
  have hk : 6 ≤ scale (sample r) := by
    rw [scale_sample]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := r)]
  have hp := scale_pos (sample r)
  have ht : 0 < mesh (sample r) / 4 := by unfold mesh; positivity
  have hs : mesh (sample r) / 4 < 1/2 := by
    unfold mesh
    field_simp
    linarith only [hk]
  have hl : Real.log (mesh (sample r)/4) + 1/2 < 0 := by
    linarith only [hs, Real.log_lt_sub_one_of_pos ht (by linarith)]
  rw [amplitude, Green.value_eq (h := mesh (sample r)) (inv_pos.mpr hp)]
  exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg
    (by unfold mesh; positivity) hl)

/-- Every symmetric comparison with the prescribed two values can be expressed
as a profile. This statement makes no boundedness assertion on the profile. -/
def ofWeights (w : SiteR r → ℝ) (hs : Site.IsSymmetric w)
    (hm : w (mid (sample r)) = limitWeight + amplitude r) (hb : w (center r) = 0) :
    Profile r where
  χ α := (w α - limitPotential (coord α)) / amplitude r
  symm := by
    intro σ α
    have hh : limitPotential (coord (σ • α)) = limitPotential (coord α) :=
      limit_symmetric _ σ α
    simp only [hs σ α, hh]
  at_mid := by
    rw [hm, limit_mid, add_sub_cancel_left, div_self (amplitude_neg r).ne]
  at_center := by
    rw [hb, center_coord, limit_center, sub_self, zero_div]

theorem ofWeights_v (w : SiteR r → ℝ) (hs : Site.IsSymmetric w)
    (hm : w (mid (sample r)) = limitWeight + amplitude r) (hb : w (center r) = 0) :
    (ofWeights w hs hm hb).v = w := by
  funext α
  unfold Profile.v
  simp only [ofWeights, mul_div_cancel₀ _ (amplitude_neg r).ne]
  ring

end Anchored
end K3


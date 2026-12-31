module

public import MirrorPeriods.Index.Sylvester
public import MirrorPeriods.Index.Subpower

/-!
# Quadratic comparison for the order of the cyclic group
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {x : ℤ} {v : State}

theorem Bounds.halves (h : Bounds x v) :
    v.P ≤ 2*v.t ∧ v.P ≤ 2*v.g := by
  have hx := h.input
  have hy := hx.trans (next_ge x)
  constructor
  · apply Int.le_of_mul_le_mul_left _ (show 0 < x-1 by omega)
    linarith only [h.forward, mul_nonneg (sub_nonneg.mpr hx) (show 0 < v.t from h.t).le]
  apply Int.le_of_mul_le_mul_left _ (show 0 < next x-1 by omega)
  linarith only [h.backward, mul_nonneg (sub_nonneg.mpr hy) (show 0 < v.g from h.g).le]

theorem Bounds.quadratic (h : Bounds x v) (hx : 3 ≤ x) {c d : ℤ}
    (hc : 1 ≤ c) (hd : 1 ≤ d) :
    v.P^2 ≤ (c*v.P+1)*v.g + d*((x-1)*v.g*v.t-1) := by
  have hp : 0 < v.P := h.P
  have hg : 0 < v.g := h.g
  have ht : 0 < v.t := h.t
  have ht' := h.halves.1.trans
    (mul_le_mul_of_nonneg_right (show 2 ≤ x-1 by omega) ht.le)
  have hb : v.P*v.g-1 ≤ (x-1)*v.g*v.t-1 := by
    linarith only [mul_le_mul_of_nonneg_right ht' hg.le]
  have ht'' := hb.trans (le_mul_of_one_le_left ((sub_nonneg.mpr
    (show 1 ≤ v.P*v.g from mul_pos hp hg)).trans hb) hd)
  linarith only [ht'', h.g, mul_le_mul_of_nonneg_right h.halves.2 hp.le,
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le hc) hg.le]

theorem Bounds.cap (h : Bounds x v) (hx : x ≤ 7) {c d : ℤ}
    (hc : c ≤ 8) (hd : 1 ≤ d) (hd' : d ≤ 2) :
    (c*v.P+1)*v.g + d*((x-1)*v.g*v.t-1) ≤ 21*v.P^2 := by
  have hp : 0 < v.P := h.P
  have hg : 0 < v.g := h.g
  have ht : 0 < v.t := h.t
  have h₁ := mul_le_mul h.upper' h.upper ht.le hp.le
  have h₂ := mul_le_mul_of_nonneg_right
    (show d*(x-1) ≤ 12 from le_trans
      (mul_le_mul_of_nonneg_left (show x-1 ≤ 6 by omega) (show 0 ≤ d by omega))
      (by omega)) (mul_pos hg ht).le
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hp.le) hg.le
  have h₄ := mul_le_mul_of_nonneg_left h.upper' hp.le
  have h₅ := le_self_pow₀ h.P (by decide : 2 ≠ (0:ℕ))
  linarith only [h₁, h₂, h₃, h₄, h₅, h.upper', hd]

theorem group_order (n : ℕ) :
    (data n).P^2 ≤ mPrime n ∧ mPrime n ≤ 21*(data n).P^2 := by
  have hb : Bounds (startX n) (data n) := bounds _ _
  rw [m_formula, E_formula]
  constructor
  · apply hb.quadratic
    all_goals rcases row_cases n with h | h <;> simp only [startX, h] <;> decide
  apply hb.cap
  all_goals rcases row_cases n with h | h <;> simp only [startX, h] <;> decide

theorem quadratic_sylvester (n : ℕ) (hn : 2 ≤ n) :
    (base n)^2 ≤ 81*mPrime n ∧ mPrime n ≤ 21*(base n)^2 := by
  obtain ⟨hu,hl⟩ := product_comparison n hn
  obtain ⟨hm,hM⟩ := group_order n
  have hp : 0 < (data n).P := (bounds _ _).P
  exact ⟨by linarith only [pow_le_pow_left₀ (show 0 < base n from base_one _).le hl 2,hm],
    hM.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu _) (by decide))⟩

theorem loss_subpower (q : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (defect n:ℤ)^q ≤ base n := by
  obtain ⟨N,h⟩ := subpower q
  exact ⟨max N 2, fun n hn => (h n (le_of_max_le_left hn)).trans
    (product_comparison n (le_of_max_le_right hn)).1⟩

end MirrorPeriods.Index

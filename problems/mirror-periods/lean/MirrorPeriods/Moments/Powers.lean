module

public import MirrorPeriods.Moments.Ladder

/-!
# Matching finite logarithmic derivatives with a uniform coefficient bound
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {x a b c z q : ℝ} {w : ℕ → ℝ} {j : ℕ}

theorem power_range (hx : 0 ≤ x) (hxa : x ≤ a) (hab : a ≤ b) {i m : ℕ} (hi : i ≤ m) :
    x^m ≤ b^i * a^(m-i) ∧ b^i * a^(m-i) ≤ b^m := by
  have h1 := pow_le_pow_left₀ hx (hxa.trans hab) i
  simpa only [← pow_add, Nat.add_sub_of_le hi] using
    And.intro (mul_le_mul h1 (pow_le_pow_left₀ hx hxa (m-i)) (pow_nonneg hx _)
      (pow_nonneg (hx.trans (hxa.trans hab)) _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx.trans hxa) hab (m-i))
        (pow_nonneg (hx.trans (hxa.trans hab)) i))

theorem power_bounds (hx : 0 ≤ x) (hxa : x ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (he : b - a = c*b) (m : ℕ) :
    c*x^m*m ≤ b^m - a^m ∧ b^m - a^m ≤ c*b^m*m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [← geom_sum₂_mul, he, Nat.add_sub_cancel]
    have hs := card_nsmul_le_sum (range (m+1)) (fun i => b^i*a^(m-i)) (x^m)
      (fun i hi => (power_range hx hxa hab (Nat.le_of_lt_succ (mem_range.mp hi))).1)
    have ht := sum_le_card_nsmul (range (m+1)) (fun i => b^i*a^(m-i)) (b^m)
      (fun i hi => (power_range hx hxa hab (Nat.le_of_lt_succ (mem_range.mp hi))).2)
    simp only [card_range, nsmul_eq_mul] at hs ht
    have hm := mul_nonneg hc (hx.trans (hxa.trans hab))
    constructor
    · simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hxa.trans hab) hc)
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) (m+1)) (pow_nonneg hx m))).trans
          (mul_le_mul_of_nonneg_right hs hm)
    simpa only [pow_succ, mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_right ht hm

theorem atom_bounds (hg : Gap q z j) (hw : 0 ≤ w j ∧ w j ≤ 1) (m : ℕ) :
    q^m * ((1-q)*w j*z^m*m) ≤ (q^j)^m - (shift q w j)^m ∧
    q^m * ((q^j)^m - (shift q w j)^m) ≤ (1-q)*w j*z^m*m := by
  have hs := shift_bounds hg.grid hw
  have hc := mul_nonneg hg.grid.sub.le hw.1
  have hp := power_bounds (mul_pos hg.grid.pos hg.pos).le
    ((mul_le_mul_of_nonneg_left hg.hi.le hg.grid.pos.le).trans
      ((pow_succ' q j).symm.trans_le hs.1)) hs.2 hc (by simp [shift, mul_sub, mul_comm]) m
  constructor
  · simpa only [mul_pow, mul_left_comm, mul_assoc, mul_comm] using hp.1
  refine (mul_le_mul_of_nonneg_left hp.2 (pow_pos hg.grid.pos m).le).trans ?_
  simpa only [pow_succ' q j, mul_pow, mul_left_comm, mul_assoc, mul_comm] using
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_pos hg.grid.pos _).le hg.lo.le m) hc) (Nat.cast_nonneg (α := ℝ) m)

end MirrorPeriods.Moments

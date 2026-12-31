module

public import MirrorPeriods.Index.Scales

/-!
# Uniform comparison with Sylvester numbers
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- One less than the e-th Sylvester number. -/
def base (e : ℕ) := syl e-1

variable {e k : ℕ}

theorem base_one (e : ℕ) : 1 ≤ base e := by
  unfold base
  have := syl_ge e
  omega

theorem base_succ (e : ℕ) : base (e+1) = base e * (base e + 1) := by
  simp [base, syl, next, mul_comm]

theorem base_add_one (e : ℕ) : base e + 1 = syl e := by simp [base]

theorem base_mul (e : ℕ) : base e * syl e = base (e+1) := by
  rw [base_succ, base_add_one]

theorem top_step (e k : ℕ) :
    base e * (exactState e (k+1)).P =
    base (e+1) * (exactState (e+1) k).P * (1+(base e)^2*(exactState (e+1) k).t) := by
  rw [exact_succ, ← base_mul e]
  simp only [step, extra, base]
  ring

theorem base_shift (e k : ℕ) :
    base (e+2*(k+1)) = base (e+1+2*k) * (1 + base (e+1+2*k)) := by
  rw [show e+2*(k+1) = e+1+2*k+1 by omega, base_succ, add_comm 1]

theorem base_sq (e : ℕ) : (base e)^2 ≤ base (e+1) := by
  rw [base_succ, sq]
  exact mul_le_mul_of_nonneg_left (by omega) (show 0 < base e from base_one e).le

theorem syl_upper (e k : ℕ) : base e * (exactState e k).P ≤ base (e+2*k) := by
  induction k generalizing e with
  | zero => simp [exactState, sequence, initial]
  | succ k ih =>
    have hb := bounds (e+1) k
    have hs := ih (e+1)
    have hy := mul_le_mul (base_sq e) hb.upper (show (0:ℤ) < _ from hb.t).le
      (show (0:ℤ) < _ from base_one (e+1)).le
    rw [top_step, base_shift]
    exact mul_le_mul hs (add_le_add le_rfl (hy.trans hs))
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (show (0:ℤ) < _ from hb.t).le))
      (show 0 < base (e+1+2*k) from base_one _).le

theorem propagate {z u X t Z h b : ℤ}
    (hz : z^2 ≤ u) (ht : X ≤ u*t) (hX : h*Z ≤ b*X)
    (hh : 0 ≤ h) (hb : h ≤ b) (hZ : 0 ≤ Z) :
    z^2*h^2 * (Z*(1+Z)) ≤ b^2*u * (X*(1+z^2*t)) := by
  have hb' := hh.trans hb
  have hh' := mul_le_mul hz hb hh ((sq_nonneg _).trans hz)
  have ht' := mul_le_mul_of_nonneg_left (hX.trans (mul_le_mul_of_nonneg_left ht hb'))
    (sq_nonneg z)
  have hy : z^2*h*(1+Z) ≤ u*b*(1+z^2*t) := by linarith only [hh', ht']
  have hpos := mul_nonneg (mul_nonneg (sq_nonneg z) hh) (add_nonneg zero_le_one hZ)
  have hr := mul_le_mul hX hy hpos ((mul_nonneg hh hZ).trans hX)
  linarith only [hr]

theorem improve_ratio (e k : ℕ) {h b : ℤ} (hh : 0 ≤ h) (hb : h ≤ b)
    (hr : h * base (e+1+2*k) ≤ b * (base (e+1) * (exactState (e+1) k).P)) :
    (base e)^2*h^2 * base (e+2*(k+1)) ≤ b^2*syl (e+1) *
      (base e*(exactState e (k+1)).P) := by
  rw [base_shift, top_step]
  have hu : base e ^ 2 ≤ syl (e+1) := by have := base_sq e; unfold base at *; omega
  exact propagate hu (bounds (e+1) k).forward hr hh hb
    (show 0 < base (e+1+2*k) from base_one _).le

theorem numeric_ratio {z a : ℤ} (hz : 1 ≤ z) (ha : a = z*(z+1)) :
    (z-2)*(a^2*(a+1)) ≤ z*(z^2*(a-2)^2) := by
  subst a
  have hh : 0 ≤ z^5*(z-1) := mul_nonneg (pow_nonneg (by omega) _)
    (sub_nonneg.mpr hz)
  linarith only [hh, sq_nonneg z, pow_nonneg (show 0 ≤ z by omega) 3, sq_nonneg (z^2)]

theorem base_two (e : ℕ) : 2 ≤ base (e+1) := by
  have := syl_large (e+1)
  unfold base
  omega

theorem syl_lower (e k : ℕ) : (base e-2) * base (e+2*k) ≤
    base e * (base e * (exactState e k).P) := by
  induction k generalizing e with
  | zero =>
    simp only [exactState, sequence, List.range'_zero, List.map_nil, List.reverse_nil,
      List.foldl_nil, initial, mul_one, mul_zero, add_zero]
    linarith only [base_one e]
  | succ k ih =>
    have ht := base_two e
    have h1 := improve_ratio e k (by omega) (by omega) (ih (e+1))
    have h2 := numeric_ratio (base_one e) (base_succ e)
    rw [base_add_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2
      (show 0 < base (e+2*(k+1)) from base_one _).le
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 < base e from base_one _).le
    apply Int.le_of_mul_le_mul_left _ (mul_pos (pow_pos
      (show 0 < base (e+1) by omega) 2) (show 0 < syl (e+1) by have := syl_ge (e+1); omega))
    linarith only [h3,h4]

theorem syl_even (k : ℕ) : 2 * base (2+2*k) ≤
    3 * (base 2 * (exactState 2 k).P) := by
  have h := syl_lower 2 k
  rw [show base 2 = 6 by decide] at h ⊢
  omega

theorem syl_odd (k : ℕ) :
    base (1+2*k) ≤ 8 * (exactState 1 k).P := by
  cases k with
  | zero => decide
  | succ k =>
    have h := improve_ratio 1 k (h := 2) (b := 3) (by decide) (by decide) (syl_even k)
    rw [show base 1 = 2 by decide, show syl (1+1) = 7 by decide] at h
    linarith only [h, (bounds 1 (k+1)).P]

theorem dimension_eq (n : ℕ) (hn : 2 ≤ n) :
    (row n).start + 2 * count n = n := by
  by_cases h : n%2 = 1
  all_goals simp [row, count, h, odd, even]
  all_goals omega

theorem product_comparison (n : ℕ) (hn : 2 ≤ n) :
    (data n).P ≤ base n ∧ base n ≤ 9*(data n).P := by
  have hu := syl_upper (row n).start (count n)
  rw [dimension_eq n hn] at hu
  constructor
  · exact (le_mul_of_one_le_left (show (0:ℤ) < _ from (bounds _ _).P).le (base_one _)).trans hu
  have hp := (bounds (row n).start (count n)).P
  unfold data
  conv_lhs => rw [← dimension_eq n hn]
  rcases row_cases n with h | h <;> rw [h] at hp ⊢
  · exact (syl_odd (count n)).trans (mul_le_mul_of_nonneg_right (by decide)
      (show (0:ℤ) < _ from hp).le)
  have he := syl_even (count n)
  rw [show base 2 = 6 by decide] at he
  change base (2+2*count n) ≤ 9*(exactState 2 (count n)).P
  omega

end MirrorPeriods.Index

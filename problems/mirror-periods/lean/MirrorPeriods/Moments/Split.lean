module

public import MirrorPeriods.Moments.Ratios
public import MirrorPeriods.Moments.FirstMoment

/-!
# Splitting a pole kernel at two consecutive grid points
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def kernel (q z : ℝ) (i : ℕ) := z / (z - q^i)

structure Gap (q z : ℝ) (j : ℕ) : Prop where
  grid : Inside q
  lo : q^(j+1) < z
  hi : z < q^j

variable {p : ℕ → ℝ} {q z x y : ℝ} {i j n : ℕ}

theorem Gap.pos (hg : Gap q z j) : 0 < z := (pow_pos hg.grid.pos _).trans hg.lo

theorem Gap.parts (hg : Gap q z j) :
    ∃ x y, Inside x ∧ Inside y ∧ q = x*y ∧ z = q^j*x := by
  have hj := pow_pos hg.grid.pos j
  have hx := div_pos hg.pos hj
  exact ⟨z/q^j, q/(z/q^j), ⟨hx, (div_lt_one hj).mpr hg.hi⟩,
    ⟨div_pos hg.grid.pos hx, (div_lt_one hx).mpr ((lt_div_iff₀ hj).mpr
      ((pow_succ' q j).symm.trans_lt hg.lo))⟩,
    (mul_div_cancel₀ _ hx.ne').symm, (mul_div_cancel₀ _ hj.ne').symm⟩

theorem right_eq (p : ℕ → ℝ) (hx : Inside x) (j a : ℕ) :
    right p x j a * x^a = p (j+1+a) := by
  rw [right, tilt, mul_assoc, ← pow_add, div_mul_cancel₀ _ (pow_pos hx.pos _).ne']

theorem left_eq (p : ℕ → ℝ) (hx : Inside x) (h : q = x*y) {b : ℕ} (hb : b ≤ j) :
    left p x j b * y^b = p (j-b) * (x*q^b) := by
  rw [left, tilt, show j+1 = j-b+(b+1) by omega, pow_add, ← mul_assoc,
    div_mul_cancel₀ _ (pow_pos hx.pos _).ne', pow_succ', h, mul_pow, mul_assoc, mul_assoc]

theorem kernel_r (hq : Inside q) (hx : Inside x) (h : q = x*y) (j a : ℕ) :
    kernel q (q^j*x) (j+1+a) = 1 / (1-y*q^a) := by
  have e : q^(j+1+a) = q^j*x*(y*q^a) := by
    rw [pow_add, pow_succ, ← mul_assoc, mul_assoc (q^j) x y, ← h]
  rw [kernel, e, ← mul_one_sub,
    ← mul_div_mul_left 1 _ (mul_pos (pow_pos hq.pos j) hx.pos).ne', mul_one]

theorem kernel_l (hq : Inside q) {b : ℕ} (hb : b ≤ j) :
    kernel q (q^j*x) (j-b) = -odds (x*q^b) := by
  have e : q^j*x = q^(j-b)*(x*q^b) := by
    rw [mul_comm x, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  rw [kernel, e, ← mul_sub_one, mul_div_mul_left _ _ (pow_pos hq.pos _).ne',
    ← neg_sub, div_neg, odds]

theorem sum_split (hj : j < n) (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), f i =
      (∑ b ∈ range (j+1), f (j-b)) + ∑ a ∈ range (n-j), f (j+1+a) := by
  simpa only [show j + 1 + (n-j) = n+1 by omega, Nat.add_sub_cancel] using
    (sum_range_add f (j+1) (n-j)).trans
      (congrArg (· + ∑ a ∈ range (n-j), f (j+1+a)) (sum_range_reflect f (j+1)).symm)

theorem balance_split (hq : Inside q) (hx : Inside x) (h : q = x*y) (hj : j < n)
    (f : ℕ → ℝ) :
    ∑ i ∈ range (n+1), p i * kernel q (q^j*x) i * f i =
      (∑ b ∈ range (j+1), -mass q y x (left p x j) b * f (j-b)) +
       ∑ a ∈ range (n-j), mass q x y (right p x j) a * f (j+1+a) := by
  rw [sum_split hj]
  refine congrArg₂ (· + ·) (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun a _ => ?_)
  · rw [kernel_l hq (Nat.le_of_lt_succ (mem_range.mp hb)), mass,
      left_eq p hx h (Nat.le_of_lt_succ (mem_range.mp hb)), odds, mul_neg, ← mul_div_assoc]
  rw [kernel_r hq hx h, mass, right_eq p hx, ← mul_div_assoc, mul_one]

end MirrorPeriods.Moments

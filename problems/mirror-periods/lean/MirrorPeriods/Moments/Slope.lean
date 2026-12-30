module

public import MirrorPeriods.Moments.Split

/-!
# The coefficient of a normalized kernel lies in the unit interval
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def dot (p : ℕ → ℝ) (n : ℕ) (f g : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), p i * f i * g i

def height (i : ℕ) := (i : ℝ)

def slope (p : ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  dot p n f height / dot p n f f

variable {p : ℕ → ℝ} {q z x y : ℝ} {j n : ℕ}

theorem mass_pos (hq : Inside q) (hx : Inside x) (hy : Inside y)
    {i : ℕ} (hi : 0 < p i) : 0 < mass q x y p i :=
  div_pos (mul_pos hi (pow_pos hx.pos i)) (hy.scale hq i).sub

theorem balance (hq : Inside q) (hx : Inside x) (h : q = x*y) (hj : j < n)
    (he : dot p n (kernel q (q^j*x)) 1 = 0) :
    ∑ i ∈ range (n-j), mass q x y (right p x j) i =
    ∑ b ∈ range (j+1), mass q y x (left p x j) b := by
  rw [dot, balance_split hq hx h hj] at he
  simp only [Pi.one_apply, mul_one, sum_neg_distrib, neg_add_eq_zero] at he
  exact he.symm

theorem numerator (hq : Inside q) (hx : Inside x) (h : q = x*y) (hj : j < n)
    (he : dot p n (kernel q (q^j*x)) 1 = 0) :
    dot p n (kernel q (q^j*x)) height =
      (∑ b ∈ range (j+1), (b:ℝ) * mass q y x (left p x j) b) +
      ((∑ a ∈ range (n-j), mass q x y (right p x j) a) +
        ∑ a ∈ range (n-j), (a:ℝ) * mass q x y (right p x j) a) := by
  have he' : dot p n (kernel q (q^j*x)) height =
      dot p n (kernel q (q^j*x)) (fun i => (i:ℝ)-j) := by
    simp only [dot, Pi.one_apply, mul_one] at he
    simp only [dot, height, mul_sub, sum_sub_distrib, ← sum_mul, he, zero_mul, sub_zero]
  rw [he', dot, balance_split hq hx h hj, ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun a _ => ?_)
  · rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hb)), sub_right_comm, sub_self,
      zero_sub, neg_mul_neg, mul_comm]
  rw [Nat.cast_add, Nat.cast_succ, add_assoc, add_sub_cancel_left, mul_comm, one_add_mul]

theorem denominator (hq : Inside q) (hx : Inside x) (hy : Inside y) (h : q = x*y)
    (hj : j < n) :
    dot p n (kernel q (q^j*x)) (kernel q (q^j*x)) =
      (∑ b ∈ range (j+1), odds (x*q^b) * mass q y x (left p x j) b) +
      ((∑ a ∈ range (n-j), mass q x y (right p x j) a) +
        ∑ a ∈ range (n-j), odds (y*q^a) * mass q x y (right p x j) a) := by
  rw [dot, balance_split hq hx h hj, ← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun b hb => ?_) (sum_congr rfl fun a _ => ?_)
  · rw [kernel_l hq (Nat.le_of_lt_succ (mem_range.mp hb)), neg_mul_neg, mul_comm]
  rw [kernel_r hq hx h, ← one_add_mul, odds, one_add_div (hy.scale hq a).sub.ne',
    sub_add_cancel, mul_comm]

theorem slope_bounds (hp : Ratios p) (hg : Gap q z j) (hj : j < n)
    (he : dot p n (kernel q z) 1 = 0) :
    0 ≤ slope p n (kernel q z) ∧ slope p n (kernel q z) ≤ 1 := by
  obtain ⟨x, y, hx, hy, h, rfl⟩ := hg.parts
  have hs := balance hg.grid hx h hj he
  have hr := first_moment hg.grid hx hy (fun i _ => hp.right hx.pos j i)
    (fun i _ => hp.left hx.pos j i) (span_right hp hx.pos j _ _) (span_left hp hx.pos j _ _) hs
  have hl := first_moment hg.grid hy hx (fun i _ => hp.left hx.pos j i)
    (fun i _ => hp.right hx.pos j i) (span_left hp hx.pos j _ _) (span_right hp hx.pos j _ _) hs.symm
  have hb : dot p n (kernel q (q^j*x)) height ≤ dot p n (kernel q (q^j*x)) (kernel q (q^j*x)) := by
    rw [numerator hg.grid hx h hj he, denominator hg.grid hx hy h hj, add_comm,
      add_right_comm, add_comm]
    exact add_le_add hr (add_le_add le_rfl hl)
  have hn : 0 ≤ dot p n (kernel q (q^j*x)) height := by
    rw [numerator hg.grid hx h hj he]
    exact add_nonneg
      (sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _)
        (mass_pos hg.grid hy hx (hp.left hx.pos j b)).le)
      (add_nonneg (sum_nonneg fun a _ => (mass_pos hg.grid hx hy (hp.right hx.pos j a)).le)
        (sum_nonneg fun a _ => mul_nonneg (Nat.cast_nonneg _)
          (mass_pos hg.grid hx hy (hp.right hx.pos j a)).le))
  exact ⟨div_nonneg hn (hn.trans hb), div_le_one_of_le₀ hb (hn.trans hb)⟩

end MirrorPeriods.Moments

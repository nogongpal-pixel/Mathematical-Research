module

public import MirrorPeriods.Moments.Kernels

/-!
# A finite first-moment estimate for balanced geometric mixtures
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {x y q : ℝ} {r l : ℕ → ℝ} {R L : ℕ}

def odds (t : ℝ) : ℝ := t / (1-t)

theorem tail_eq (hx : Inside x) (a k : ℝ) (n : ℕ) :
    (∑ i ∈ range n, ((i:ℝ)-k)*(a*x^i)) =
      (odds x - k) * (a/(1-x)) - (odds x + n - k) * (a/(1-x)) * x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, pow_succ, odds]
    field_simp [hx.sub.ne']
    ring

theorem tail_le (hx : Inside x) {a : ℝ} (ha : 0 ≤ a) {k n : ℕ} (hk : k ≤ n) :
    (∑ i ∈ range n, ((i:ℝ)-k)*(a*x^i)) ≤ (odds x - k) * (a/(1-x)) := by
  rw [tail_eq hx]
  exact sub_le_self _ (mul_nonneg (mul_nonneg
    (sub_nonneg.mpr ((Nat.cast_le.mpr hk).trans (le_add_of_nonneg_left (div_nonneg hx.pos.le hx.sub.le))))
    (div_nonneg ha hx.sub.le)) (pow_nonneg hx.pos.le _))

theorem mixture_le (hq : Inside q) (hx : Inside x) (hy : Inside y)
    (hl : ∀ b < L, 0 < l b) {k : ℕ} (hk : k ≤ R) :
    (∑ i ∈ range R, ((i:ℝ)-k) * mixture q x y l L i) ≤
    ∑ b ∈ range L, (odds (x*q^b) - k) * mass q y x l b := by
  simp only [mixture, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun b hb => tail_le (hx.scale hq b)
    (mul_nonneg (hl _ (mem_range.mp hb)).le (pow_nonneg hy.pos.le _)) hk

theorem centered {f g : ℕ → ℝ} (h : Crossing R (fun i => f i - g i)) :
    ∃ k ≤ R, (∑ i ∈ range R, ((i:ℝ)-k) * f i) ≤
             ∑ i ∈ range R, ((i:ℝ)-k) * g i := by
  obtain ⟨k, hk, h₁, h₂⟩ := cut h
  exact ⟨k, hk, sum_le_sum fun i hi => (lt_or_ge i k).elim
    (fun ht => mul_le_mul_of_nonpos_left (sub_nonneg.mp (h₁ _ ht))
      (sub_nonpos.mpr (Nat.cast_le.mpr ht.le)))
    (fun ht => mul_le_mul_of_nonneg_left (sub_nonpos.mp (h₂ _ ht (mem_range.mp hi)))
      (sub_nonneg.mpr (Nat.cast_le.mpr ht)))⟩

theorem first_moment (hq : Inside q) (hx : Inside x) (hy : Inside y)
    (hr : ∀ i < R, 0 < r i) (hl : ∀ b < L, 0 < l b)
    (h : Span R L r l) (h' : Span L R l r)
    (hs : ∑ i ∈ range R, mass q x y r i = ∑ b ∈ range L, mass q y x l b) :
    (∑ i ∈ range R, (i:ℝ) * mass q x y r i) ≤
    ∑ b ∈ range L, odds (x*q^b) * mass q y x l b := by
  obtain ⟨k, hk, hc⟩ := centered (f := mass q x y r) (g := mixture q x y l L)
    (comparison hq hx hy hr h h')
  simpa only [sub_mul, sum_sub_distrib, ← mul_sum, hs, sub_le_sub_iff_right] using
    hc.trans (mixture_le hq hx hy hl hk)

end MirrorPeriods.Moments

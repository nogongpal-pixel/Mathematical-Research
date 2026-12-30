module

public import MirrorPeriods.Moments.Variation

/-!
# Comparison of the two geometric mixtures
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

structure Inside (x : ℝ) : Prop where
  pos : 0 < x
  lt : x < 1

variable {x y q : ℝ} {r l : ℕ → ℝ} {R L : ℕ}

theorem Inside.sub (h : Inside x) : 0 < 1-x := sub_pos.mpr h.lt

theorem Inside.scale (hx : Inside x) (hq : Inside q) (n : ℕ) : Inside (x*q^n) :=
  ⟨mul_pos hx.pos (pow_pos hq.pos n),
    (mul_le_of_le_one_right hx.pos.le (pow_le_one₀ hq.pos.le hq.lt.le)).trans_lt hx.lt⟩

/-- No valley between endpoints on opposite sides of the split. -/
def Span (R L : ℕ) (r l : ℕ → ℝ) : Prop :=
  ∀ i < R, ∀ a < L, ∀ b ≤ a, min (r i) (l a) ≤ l b

def mass (q x y : ℝ) (r : ℕ → ℝ) (i : ℕ) := r i * x^i / (1-y*q^i)

def mixture (q x y : ℝ) (l : ℕ → ℝ) (L i : ℕ) :=
  ∑ b ∈ range L, (l b * y^b) * (x*q^b)^i

theorem mixture_eq (q x y : ℝ) (l : ℕ → ℝ) (L i : ℕ) :
    mixture q x y l L i = (∑ b ∈ range L, l b * (y*q^i)^b) * x^i := by
  rw [mixture, sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm b i,
    mul_comm (x^i), ← mul_assoc, ← mul_assoc]

theorem mass_cmp (hx : Inside x) (hq : Inside q) (hy : Inside y) (i : ℕ) :
    mass q x y r i < mixture q x y l L i ↔ r i < abel L l (y*q^i) := by
  rw [mass, mixture_eq, div_lt_iff₀ (hy.scale hq i).sub, mul_comm _ (1-y*q^i), ← mul_assoc,
    mul_lt_mul_iff_left₀ (pow_pos hx.pos i), abel]

theorem exists_above {c : ℝ} (hc : 0 < c) (hx : Inside x) (h : c < abel L l x) :
    ∃ b < L, c < l b := by
  by_contra hn
  rw [← sub_pos, abel_shift] at h
  exact h.not_ge (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hx.sub.le
    (sum_nonpos fun b hb => mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_of_not_gt fun ht => hn ⟨b, mem_range.mp hb, ht⟩))
      (pow_nonneg hx.pos.le _))).trans (mul_pos hc (pow_pos hx.pos _)).le))

theorem Span.cross (h : Span R L r l) {i : ℕ} (hi : i < R) :
    Crossing L (fun b => l b - r i) := fun b a hba ha hb => sub_nonpos.mpr (le_of_not_gt fun he =>
    (sub_neg.mp hb).not_ge ((le_min le_rfl he.le).trans (h i hi a ha b hba)))

theorem comparison (hq : Inside q) (hx : Inside x) (hy : Inside y)
    (hr : ∀ i < R, 0 < r i) (h : Span R L r l) (h' : Span L R l r) :
    Crossing R (fun i => mass q x y r i - mixture q x y l L i) := by
  intro i j hij hj hd
  have hi := lt_of_le_of_lt hij hj
  have he := (mass_cmp hx hq hy i).mp (sub_neg.mp hd)
  obtain ⟨b, hb, hb'⟩ := exists_above (hr i hi) (hy.scale hq i) he
  have hrj := (min_le_iff.mp (h' b hb j hj i hij)).resolve_left hb'.not_ge
  have hf := hrj.trans (abel_ge (h.cross hi) (hr i hi).le (hy.scale hq j).pos
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.pos.le hq.lt.le hij) hy.pos.le)
    (hy.scale hq i).lt he.le)
  apply sub_nonpos.mpr
  rw [mass, mixture_eq, div_le_iff₀ (hy.scale hq j).sub, mul_comm _ (1-y*q^j), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hf (pow_nonneg hx.pos.le _)

end MirrorPeriods.Moments

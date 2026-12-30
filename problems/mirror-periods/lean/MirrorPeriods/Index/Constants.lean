module

public import MirrorPeriods.Index.Bounds

/-!
# Numerical constants for the two parities
-/

@[expose] public section
namespace MirrorPeriods.Index

def cap (x c : ℤ) := (x-1)^2 + c*(x-1)^3 +
  c*(x-1)^2*(next x-1)*x*(1+(x-1)^2)

abbrev Feasible (x A : ℤ) := A*next x ≤ x*(x-1)^2*(next x-1)

structure Fits (x c η A B M C : ℤ) : Prop where
  base : 2 ≤ x
  coeff : 1 ≤ c
  sub : 1 ≤ η
  lim : η ≤ 2
  Apos : 2 ≤ A
  Bpos : 1 ≤ B
  Mpos : 1 ≤ M
  Cpos : 1 ≤ C
  first : Feasible x A
  second : Feasible (next x) B
  scale : M*x*next x ≤ (c*x+η*(x-1)^2)*(next x-1)
  comparison : (cap x c)^8 ≤ C^8 * M^3 * A^6 * B^4

theorem fits_odd : Fits 3 1 1 10 240 2 4 := by constructor <;> decide +kernel

theorem fits_even : Fits 7 8 2 246 75000 17 64 := by constructor <;> decide +kernel

variable {x A : ℤ} {v : State}

theorem Feasible.lower (h : Feasible x A) (hx : 2 ≤ x) (hv : Bounds (next x) v) :
    A*v.P ≤ x*extra v.t x := by
  have hx' : 0 < x := by omega
  have hu := hx'.trans_le (next_ge x)
  apply Int.le_of_mul_le_mul_left _ hu
  unfold extra
  linarith only [mul_le_mul_of_nonneg_right (show A*next x ≤ _ from h)
    (show 0 < v.P from hv.P).le, mul_le_mul_of_nonneg_left hv.forward
    (mul_nonneg hx'.le (sq_nonneg (x-1))), mul_pos hx' hu]

theorem Feasible.square (h : Feasible x A) (hx : 2 ≤ x) (hv : Bounds (next x) v) :
    A*v.P^2 ≤ (step v x).P := by
  have ht := mul_le_mul_of_nonneg_left (h.lower hx hv) (show 0 < v.P from hv.P).le
  simp only [step]
  linarith only [ht]

end MirrorPeriods.Index

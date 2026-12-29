import GridDefs
import RatioMonotone

/-!
# Ordinary fractional-board bound in natural powers

For a sparse grid of side n and denominator D, cells and the two signed
diagonal slack vectors have combined numerator sum (4t+2-n)D.
The exponential of their entropy times D is D^((4t+2-n)D)/gridMoment.
The scalar (h!/h^h)^6, h = n/2 rounded down, accounts for −3n + o(n)
in the logarithm. The comparison below is an explicit input about ordinary
queens. It is independent of rotations, packings and their marginals.
-/
namespace QueensGrid
open QueensGrowth QueensUpper QueensShift QueensPerm QueensPadding

def massPower (n t D : Nat) := D ^ ((4*t + 2 - n)*D)
def adjNum (n : Nat) := fact (n/2)^6
def adjDen (n : Nat) := ((n/2)^(n/2))^6

def OrdinaryBoundAt (n p : Nat) : Prop :=
  ∀ D, 0 < D → ∀ X : Matrix, Admissible n D X → ∀ t, n-1 ≤ t → t ≤ n →
    (massPower n t D * (adjNum n)^D)^p ≤
    (2^n)^D * (gridMoment t D X * (adjDen n)^D * (Q n)^D)^p

def OrdinaryGridLower : Prop :=
  ∀ p, 0 < p → Eventually (fun n => OrdinaryBoundAt n p)

/-- Exact cancellation of the factorial penalties. -/
theorem adjust {k : Nat} (hk : 0 < k) (N : Nat) :
    numerator k N ^ 4 * (adjDen (4*k)) ^ 3 ≤
    (((2^k * N^(3*k)) ^ 4 * adjNum (4*k)) ^ 3) * penalty k ^ 4 := by
  let F := fact (2*k)
  let H := (2*k)^(2*k)
  let J := fact (3*k)
  let V := (3*k)^(3*k)
  let U := 2^k * N^(3*k)
  have cmp : (H^3 * J^2)^10 ≤ (V^2 * F^3)^10 := Nat.pow_le_pow_left (ratio_23 hk) _
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul H,← Nat.pow_mul J,
      ← Nat.pow_mul V,← Nat.pow_mul F] at cmp
  unfold adjDen adjNum
  rw [show 4*k/2=2*k by omega]
  change (U^3 * J^5 * H^3)^4 * (H^6)^3 ≤ (U^4 * F^6)^3 * (F^3 * V^5)^4
  rw [Nat.mul_pow, Nat.mul_pow (U^3), Nat.mul_pow (U^4), Nat.mul_pow (F^3),
      ← Nat.pow_mul U, ← Nat.pow_mul U, ← Nat.pow_mul J, ← Nat.pow_mul H,
      ← Nat.pow_mul H, ← Nat.pow_mul F, ← Nat.pow_mul F, ← Nat.pow_mul V,
      Nat.mul_assoc _ (H^_), ← Nat.pow_add H]
  calc
    _ = U^12 * (H^30 * J^20) := by ac_rfl
    _ ≤ U^12 * (V^20 * F^30) := Nat.mul_le_mul_left _ cmp
    _ = _ := by rw [show 30=6*3+3*4 by decide,Nat.pow_add F]; ac_rfl

theorem normalize {n D p z w : Nat} (s : Nat) (hn : n ≤ 5*s)
    (h : z^(5*p) ≤ (2^n)^D * w^(5*p)) :
    z^p ≤ (2^s)^D * w^p := by
  apply le_pow_cancel (d := 5) (by decide)
  rw [Nat.mul_pow, ← Nat.pow_mul z, ← Nat.pow_mul w, Nat.mul_comm p 5,
      pow_flip _ D, ← Nat.pow_mul 2, Nat.mul_comm s 5]
  exact Nat.le_trans h (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hn) _))

end QueensGrid

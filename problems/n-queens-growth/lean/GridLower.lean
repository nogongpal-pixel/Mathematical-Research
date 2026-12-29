import GridTheorem
import CutRate
import WidthPower
import WeightEnergy
import DirectCount
import TrackBound

/-!
# Removing the multiplicative losses in the lower bound

All powers in the finite comparison use the inflated lower test u/v.
Its gap to a/b pays the cost of the completion records. The parameter
m = a*v is fixed before k tends to infinity.
-/
namespace QueensGrid
open QueensGrowth QueensGreedy

variable {k a b u v x y n : Nat} {c : Int}

theorem absorb_power (h : (x^k)^(8*a) ≤ (2^k)^2 * y^(8*a)) :
    ((x^k)^4)^a ≤ 2^k * (y^4)^a := by
  apply le_pow_cancel (d := 2) (by decide)
  rw [Nat.mul_pow (2^k),← Nat.pow_mul (x^k) 4,← Nat.pow_mul y 4,
    ← Nat.pow_mul (x^k),← Nat.pow_mul y,show 4*a*2 = 8*a by omega]
  exact h

theorem absorb_test (ha : 0 < a) (hv : 0 < v) (gap : a*v < u*b)
    (h : (roundUp u v n ^ k) ^ (8*(a*v)) ≤ (2^k)^2 * y^(8*(a*v))) :
    (a*n)^k ≤ b^k*y := by
  have hm := Nat.mul_pos ha hv
  refine Root.from_lower hm (Nat.pow_pos (by decide)) (Nat.pow_pos hv)
    (Root.amplify hm gap k n) ?_ (absorb_power h)
  rw [← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (up_ge hv) _) _

def priceTarget (k : Nat) (c : Int) (u v m : Nat) :=
  (roundUp u v (orderNat k c) ^ k) ^ (8*m)

theorem weight_test (hc : c=0 ∨ c=1) {m : Nat} (large : 2^(192*m) ≤ k)
    {f : Density k} (acc : Accuracy f c) (fail : Rare f c)
    (energy : EnergyAt f c m (priceTarget k c u v m)) :
    priceTarget k c u v m ≤ (2^k)^2 * A k c ^ (8*m) :=
  direct_bound hc large acc
    (energy_paid (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) large) hc energy) fail

theorem lower_test (ha : 0 < a) (hv : 0 < v) (gap : a*v < u*b)
    (h : Eventually (fun k => priceTarget k c u v (a*v) ≤ (2^k)^2 * A k c ^ (8*(a*v)))) :
    Eventually (fun k => (a*orderNat k c)^k ≤ b^k*A k c) := by
  obtain ⟨N,r⟩ := h
  exact ⟨N,fun k hk => absorb_test ha hv gap (r k hk)⟩

theorem counts_of_tests (hc : c=0 ∨ c=1)
    (root : RootTests c (fun k => A k c) Below Above) (a : Nat → Nat)
    (counts : ∀ k, CountsN (orderNat k c) (a k)) :
    RootTests c a Below Above ∧
    RootTests c (fun k => a k / 2^k) (halfTest Below) (halfTest Above) := by
  have e : a = fun k => A k c := by
    funext k
    rw [(countsN_iff _ _).mp (counts k)]
    apply total_admissible hc
    unfold orderNat QueensGeometry.order
    omega
  rw [e]
  exact ⟨root,scaled_root root⟩

#print axioms weight_test
#print axioms lower_test
end QueensGrid

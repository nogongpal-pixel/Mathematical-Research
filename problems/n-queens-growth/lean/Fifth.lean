import Ratio
import Twenty

/-!
# An unconditional exponential upper bound

This consequence uses neither of the missing entropy inputs, nor a
counting theorem on the ordinary board or on the torus.
-/
namespace QueensUpper
open QueensGrowth QueensShift QueensPerm

theorem numerical {a P t C x y V w d : Nat} (hp : 0 < P) (hy : 0 < y) (hd : 0 < d)
    (h : (a*P)^d ≤ t * C^d) (g : x*C ≤ y*V*P) (s : t * w^d * y^d ≤ x^d) :
    w*a ≤ V := by
  apply le_pow_cancel hd
  apply Nat.le_of_mul_le_mul_left (c := y^d) _ (Nat.pow_pos hy)
  apply Nat.le_of_mul_le_mul_right (c := P^d) _ (Nat.pow_pos hp)
  calc
    _ = w^d * y^d * (a*P)^d := by rw [Nat.mul_pow w,Nat.mul_pow a]; ac_rfl
    _ ≤ w^d * y^d * (t*C^d) := Nat.mul_le_mul_left _ h
    _ = (t * w^d * y^d) * C^d := by ac_rfl
    _ ≤ x^d * C^d := Nat.mul_le_mul_right _ s
    _ ≤ _ := by
      rw [← Nat.mul_pow, ← Nat.mul_pow y, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left g d

theorem fifth_eventually (c : Int) (hc : c=0 ∨ c=1) :
    Eventually fun k => 5^k * A k c ≤ (4*k)^k := by
  obtain ⟨b,d,hb,hd,M,hs⟩ := twenty
  refine ⟨max (max b M) (max (scale d) (max 4 (22*threshold d))), ?_⟩
  intro k hk
  have h4 : 4 ≤ k := by omega
  have pos : 0 < penalty k := Nat.mul_pos (Nat.pow_pos (fact_pos _))
    (Nat.pow_pos (Nat.pow_pos (by omega)))
  have a := unconditional_upper hc hd (by omega) h4 (by omega)
  have bnd := numerical pos (Nat.pow_pos (Nat.pow_pos hb)) hd a (ratio_cap hb (by omega))
    (hs k (by omega))
  rw [← Nat.mul_pow] at bnd
  have h := le_pow_cancel (by decide : 0 < 3) bnd
  have p : 20^k = 4^k * 5^k := Nat.mul_pow 4 5 k
  have q : (16*k)^k = 4^k * (4*k)^k := by
    rw [← Nat.mul_pow, ← Nat.mul_assoc]
  rw [p,q,Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

/-- In particular for n=4k or 4k+1, the actual counts a(n) satisfy
5^k a(n) ≤ n^k and 10^k (a(n)/2^k) ≤ n^k for all sufficiently large k. -/
theorem fifth (hc : c=0 ∨ c=1) :
    Eventually fun k =>
      let n := orderNat k c
      5^k * total n ≤ n^k ∧ 10^k * (total n / 2^k) ≤ n^k := by
  obtain ⟨N,h⟩ := fifth_eventually c hc
  refine ⟨N, ?_⟩
  intro k hk
  have e : total (orderNat k c) = A k c := by
    apply total_admissible hc
    unfold orderNat QueensGeometry.order
    omega
  have b := Nat.le_trans (h k hk)
    (Nat.pow_le_pow_left (show 4*k ≤ orderNat k c from Nat.le_add_right _ _) k)
  simp only [e, exact_scaled]
  refine ⟨b,?_⟩
  rw [show (10:Nat) = 5*2 by rfl, Nat.mul_pow, Nat.mul_assoc, ← factor]
  exact b

#print axioms fifth
end QueensUpper

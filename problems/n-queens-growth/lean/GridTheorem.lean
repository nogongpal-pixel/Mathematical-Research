import GridEntropy
import CutUpper

/-!
# Unconditional upper bound by the finite-grid variational constant

All admissible finite integer grids participate in the cut. Its upper
tests apply simultaneously to both orders and to the scaled counts.
-/
namespace QueensGrid
open QueensGrowth

theorem covers_sixteen : Covers 16 1 := by
  intro n hn D hD X ok t lo hi b hb
  rw [Nat.one_pow,Nat.mul_one]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (entropy_bound hn hD ok lo hi)) ?_
  rw [Nat.mul_assoc,← Nat.mul_pow,Nat.mul_comm ((16*n)^n)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_succ b) _) _)) _)

theorem above_pos : Above 17 1 :=
  ⟨by decide,by decide,16,1,by decide,by decide,by decide,covers_sixteen⟩

def UpperTests (c : Int) (X : Nat → Nat) (U : Test) :=
  ∀ u v, U u v → Eventually (fun k => v^k * X k ≤ (u * orderNat k c)^k)

variable {c : Int}

theorem upper_cut (hc : c=0 ∨ c=1) : UpperTests c (fun k => A k c) Above := by
  intro u v h
  obtain ⟨a,b,h',gap⟩ := rounded.upper_round u v h
  obtain ⟨ha,hb,x,y,hx,hy,g,cov⟩ := h'
  have hm := Nat.mul_pos ha h.2.1
  obtain ⟨M,rate⟩ := price_rate hc hx hy cov hm
  refine ⟨M+b*y+(10*a*(a*v)+4)*(a*v)+1,?_⟩
  intro k hk
  let n := orderNat k c
  have size : n = 4*k ∨ n = 4*k+1 := by unfold n orderNat; omega
  have pos : 0 < a*n := Nat.mul_pos ha (by omega)
  have test : (b^k)^4 * (roundUp x y n ^ n) ≤ ((a*n)^k)^4 * (a*n) := by
    rw [← Nat.pow_mul,← Nat.pow_mul, Nat.mul_comm k, ← Nat.pow_succ]
    calc
      _ ≤ b^n * roundUp x y n ^ n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
      _ ≤ (a*n)^n := by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (up_le hy g (by omega)) _
      _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  exact Root.from_upper hm (Nat.pow_pos hb) (Root.amplify hm gap k n)
    test (Root.poly_exp a hm (by omega) (by omega)) (rate k (by omega))

theorem upper_both (hc : c=0 ∨ c=1) :
    UpperTests c (fun k => total (orderNat k c)) Above ∧
    UpperTests c (fun k => total (orderNat k c) / 2^k) (halfTest Above) := by
  have eq : ∀ k, total (orderNat k c) = A k c := by
    intro k
    apply total_admissible hc
    unfold orderNat QueensGeometry.order
    omega
  simp only [eq]
  refine ⟨upper_cut hc,?_⟩
  intro a b hab
  obtain ⟨N,test⟩ := upper_cut hc (2*a) b hab
  refine ⟨N,fun k hk => ?_⟩
  have h := test k hk
  dsimp only at h ⊢
  rw [factor,Nat.mul_assoc 2,Nat.mul_pow 2,Nat.mul_left_comm (b^k)] at h
  rw [exact_scaled]
  exact Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))

theorem actual_upper (hc : c=0 ∨ c=1) (a : Nat → Nat)
    (counts : ∀ k, CountsN (orderNat k c) (a k)) :
    UpperTests c a Above ∧ UpperTests c (fun k => a k / 2^k) (halfTest Above) := by
  have e : a = fun k => total (orderNat k c) :=
    funext (fun k => (countsN_iff _ _).mp (counts k))
  rw [e]
  exact upper_both hc

#print axioms actual_upper
end QueensGrid

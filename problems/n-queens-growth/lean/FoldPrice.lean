import FoldGap

namespace QueensFold
open QueensGrowth QueensGrid

private theorem polynomial (H b y : Nat) :
    ∃ F, 0<F ∧ ∀ k D, 0<k → D≤H*k →
      ((4^4*(16*D)^2) * (D^3 * ((b^(b+1))^3*y))) ≤ (F*k)^6 := by
  let Z := (b^(b+1))^3*y
  let F := 4^4*Z+16*H+1
  refine ⟨F,by unfold F; omega,?_⟩
  intro k D hk le
  have d : 16*D ≤ F*k := Nat.le_trans (Nat.mul_le_mul_left _ le) (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right k (by unfold F; omega))
  have e : 4^4*Z ≤ F*k := Nat.le_trans (by unfold F; omega : 4^4*Z ≤ F)
    (Nat.le_mul_of_pos_right F hk)
  calc
    _ = 4^4*Z*((16*D)^2 * D^3) := by unfold Z; ac_rfl
    _ ≤ F*k*((F*k)^2 * (F*k)^3) := Nat.mul_le_mul e (Nat.mul_le_mul
      (Nat.pow_le_pow_left d _) (Nat.pow_le_pow_left (by omega) _))
    _ = _ := by rw [← Nat.pow_add,Nat.mul_comm,Nat.pow_succ (F*k) 5]

theorem price_gap {u v x y q H : Nat} (hu : 0<u) (hv : 0<v) (hy : 0<y)
    (gap : u*y < x*v) (hq : 0<q) (hH : 0<H) (b : Nat) :
    Eventually fun k => ∀ (c : Int) (N D s : Nat), c=0 ∨ c=1 →
      4*k+2 ≤ N → s ≤ k*(4*D) → D ≤ H*k → N*D-s ≤ H*k → k*k ≤ q*s →
      (roundUp u v (orderNat k c)*y*(k*(4*D))^3)^s *
        ((4^4 * (16*D)^2) * (D^3 * ((b^(b+1))^3*y)))^(N*D-s) ≤ (x*N*s^3)^s := by
  obtain ⟨a,d,ha,_,lo,hi⟩ := between hu hv hy gap
  obtain ⟨F,hF,poly⟩ := polynomial H b y
  obtain ⟨M,hM⟩ := relative_gap (Nat.mul_pos ha hy) hi hq hH hF
  refine ⟨M+d*v+1,?_⟩
  intro k large c N D s hc size cap hD lost floor
  have le : k*(4*D) ≤ N*D := by
    rw [← Nat.mul_assoc,Nat.mul_comm k 4]
    exact Nat.mul_le_mul_right D (by omega)
  apply hM k (by omega) s _ _ _ _ _ floor lost (poly k D (by omega) hD) (by omega)
  have hn : d*v ≤ orderNat k c ∧ orderNat k c ≤ N := by unfold orderNat; omega
  calc
    _ = (d*roundUp u v (orderNat k c))*(x*y) := by ac_rfl
    _ ≤ (a*N)*(x*y) := Nat.mul_le_mul_right _
      (Nat.le_trans (up_le hv lo hn.1) (Nat.mul_le_mul_left _ hn.2))
    _ = _ := by ac_rfl

end QueensFold

import FoldBase

/-!
# Uniform bounds for normalization after cropping

The number of deleted entries in each signed row is bounded in terms
of the original grid. Increasing the common subdivision factor absorbs
this error while retaining diagonal slack. The resulting regularity
constant is independent of the size of the target board.
-/
namespace QueensFold

def cropError (q C : Nat) := C*(16*q+8)
def regularity (q C : Nat) := 32*C + q*(8*C) + q*cropError q C + 1

variable {k q C s m E H : Nat}

structure NormBounds (k m C E s H : Nat) : Prop where
  pos : 0 < s
  fits : H ≤ k
  lower : ∀ w, 8 ≤ w → s ≤ H*k*(k*w)
  upper : ∀ w, w ≤ 8*C → k*(k*w) ≤ H*s
  slack : ∀ d, d ≤ 4*(m*(C-1)) → (H+1)*(k*d) ≤ H*s
  primary : ∀ L, L ≤ 4*(m*C) → 4*(m*C) ≤ L+E →
    k * (((k*L:Nat):Int) - s).natAbs ≤ H*s

theorem norm_bounds (hq : 0<q) (hC : 0<C)
    (large : q*(cropError q C + 1) + regularity q C + 1 ≤ k)
    (inside : 4*k+2 ≤ m*q) (outer : m*q ≤ 4*k+4*q)
    (err : E ≤ cropError q C)
    (hi : s ≤ k*(4*(m*C))) (lo : k*(4*(m*C)) ≤ s+k*E) :
    NormBounds k m C E s (regularity q C) := by
  let H := regularity q C
  have sH : 32*C ≤ H ∧ q*(8*C) ≤ H ∧ q*cropError q C ≤ H := by
    unfold H regularity
    omega
  have qk : q ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right q (show 0<cropError q C+1 by omega)) (by omega)
  have href : cropError q C + 1 ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [Nat.mul_comm]
    omega
  have pm : 0 < m := by omega
  have pmc : m ≤ m*C := Nat.le_mul_of_pos_right _ hC
  have top : m ≤ 8*k := Nat.le_trans (Nat.le_mul_of_pos_right _ hq) (by omega)
  have pe : E ≤ m := by omega
  have pk : 0 < k := by omega
  have min : k*m ≤ s := by
    have d := Nat.mul_le_mul_left k (show m+E ≤ 4*(m*C) by omega)
    rw [Nat.mul_add] at d
    omega
  have budget : ∀ a, q*a ≤ H → k*(k*a) ≤ H*s := by
    intro a ha
    have h : k*a ≤ m*H := Nat.le_trans (Nat.mul_le_mul_right _ (show k ≤ m*q by omega))
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ ha)
    exact Nat.le_trans (Nat.mul_le_mul_left k h)
      (by rw [← Nat.mul_assoc,Nat.mul_comm _ H]; exact Nat.mul_le_mul_left _ min)
  refine ⟨Nat.lt_of_lt_of_le (Nat.mul_pos pk pm) min,by omega,?_,?_,?_,?_⟩
  · intro w hw
    have bound : 4*(m*C) ≤ H*k := by
      calc
        _ ≤ 4*((8*k)*C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ top)
        _ = (32*C)*k := by rw [show 32=4*8 by decide]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ sH.1
    exact Nat.le_trans hi (Nat.le_trans (Nat.mul_le_mul_left k bound)
      (by
        rw [Nat.mul_comm k (H*k)]
        exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))))
  · intro w hw
    exact budget w (Nat.le_trans (Nat.mul_le_mul_left q hw) sH.2.1)
  · intro d hd
    have dc : d + 4*m ≤ 4*(m*C) := by
      have eq : m*(C-1)+m=m*C := by rw [Nat.mul_sub,Nat.mul_one]; omega
      omega
    have ds : k*d+k*m ≤ s := by
      have b := Nat.mul_le_mul_left k (show d+m+E ≤ 4*(m*C) by omega)
      rw [Nat.mul_add,Nat.mul_add] at b
      omega
    have dh : d ≤ H*m := by
      calc
        _ ≤ 4*(m*C) := by omega
        _ = (4*C)*m := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have small : k*d ≤ H*(k*m) := by
      rw [Nat.mul_left_comm H k]
      exact Nat.mul_le_mul_left k dh
    calc
      _ = H*(k*d)+k*d := Nat.succ_mul _ _
      _ ≤ H*(k*d)+H*(k*m) := Nat.add_le_add_left small _
      _ = H*(k*d+k*m) := (Nat.mul_add _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left H ds
  · intro L a b
    have up := Nat.mul_le_mul_left k a
    have down := Nat.mul_le_mul_left k b
    rw [Nat.mul_add] at down
    have dif : (((k*L:Nat):Int) - s).natAbs ≤ k*E := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ dif)
      (budget E (Nat.le_trans (Nat.mul_le_mul_left _ err) sH.2.2))

theorem NormBounds.enough (b : NormBounds k m C E s H) (hk : 0<k) (w : Nat) (hw : 8≤w) :
    s ≤ k*w*(2*k)^3 := by
  have h : H*k ≤ (2*k)^3 := by
    calc
      _ ≤ (2*k)*(2*k) := Nat.mul_le_mul (by have := b.fits; omega) (by omega)
      _ = (2*k)^2 := (Nat.pow_two _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.mul_comm (k*w)]
  exact Nat.le_trans (b.lower w hw) (Nat.mul_le_mul_right _ h)

#print axioms norm_bounds
end QueensFold

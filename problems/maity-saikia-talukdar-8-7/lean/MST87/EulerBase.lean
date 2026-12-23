import MST87.Stretch
import MST87.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MST87.Euler
noncomputable section
open PowerSeries Finset

def e (A B : ℕ) (z : ℤ) : ℕ := ((A:ℤ)*z*(z-1)/2 + (B:ℤ)*z).toNat
def s (A B : ℕ) (z : ℤ) : PS := (-1:PS)^z.natAbs * X^(e A B z)
def w (A B n m : ℕ) (z : ℤ) : PS :=
  if -(m:ℤ) ≤ z ∧ z ≤ n then
    s A B z * f (n+m) A * invOfUnit (f ((n:ℤ)-z).toNat A * f ((m:ℤ)+z).toNat A) 1
  else 0

theorem w_zero (A B n m : ℕ) (z : ℤ) (h : z < -(m:ℤ) ∨ (n:ℤ)<z) : w A B n m z=0 :=
  if_neg (by omega)

theorem w_initial (A B : ℕ) : w A B 0 0 0=1 := by
  simpa [w,s,e,f] using (invOfUnit_mul (1:PS) 1 (by simp))

lemma f_cc (N A : ℕ) (ha : 0 < A) : constantCoeff (f N A) = 1 := by
  simp [f, map_prod, ha.ne']

lemma w_clear (A B n m : ℕ) (z : ℤ) (ha : 0 < A)
    (h : -(m:ℤ) ≤ z ∧ z ≤ n) :
    w A B n m z * (f ((n:ℤ)-z).toNat A * f ((m:ℤ)+z).toNat A) =
      s A B z * f (n+m) A := by
  rw [w, if_pos h, mul_assoc, invOfUnit_mul _ _ (by simp [f_cc _ _ ha]), mul_one]

lemma w_clearL (A B n m : ℕ) (z : ℤ) (ha : 0 < A)
    (h : -(m:ℤ) ≤ z ∧ z ≤ n+1) :
    w A B n m z * (f ((n:ℤ)+1-z).toNat A * f ((m:ℤ)+z).toNat A) =
      s A B z * f (n+m) A * (1-X^(A*((n:ℤ)+1-z).toNat)) := by
  by_cases hz : z ≤ n
  · rw [show ((n:ℤ)+1-z).toNat = ((n:ℤ)-z).toNat + 1 by omega, fsucc, mul_right_comm (f _ A),
      ← mul_assoc, w_clear _ _ _ _ _ ha ⟨h.1,hz⟩]
  · simp [w_zero A B n m z (by omega), show ((n:ℤ)+1-z).toNat=0 by omega]

lemma w_clearR (A B n m : ℕ) (z : ℤ) (ha : 0 < A)
    (h : -(m:ℤ)-1 ≤ z ∧ z ≤ n) :
    w A B n m z * (f ((n:ℤ)-z).toNat A * f ((m:ℤ)+1+z).toNat A) =
      s A B z * f (n+m) A * (1-X^(A*((m:ℤ)+1+z).toNat)) := by
  by_cases hz : -(m:ℤ) ≤ z
  · rw [show ((m:ℤ)+1+z).toNat = ((m:ℤ)+z).toNat + 1 by omega, fsucc, ← mul_assoc (f _ A),
      ← mul_assoc, w_clear _ _ _ _ _ ha ⟨hz,h.2⟩]
  · simp [w_zero A B n m z (by omega), show ((m:ℤ)+1+z).toNat=0 by omega]

lemma e_cast (A B : ℕ) (z : ℤ) (hb : B ≤ A) :
    (e A B z : ℤ) = (A:ℤ)*z*(z-1)/2+B*z := by
  apply Int.toNat_of_nonneg
  rcases lt_trichotomy z 0 with hz|hz|hz
  · have h : 0 ≤ (A:ℤ)*z*(z+1) := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by omega) hz.le) (by omega)
    have h' : (A:ℤ)*z ≤ (B:ℤ)*z := mul_le_mul_of_nonpos_right (by omega) hz.le
    rw [show (A:ℤ)*z*(z-1)=A*z*(z+1)-2*((A:ℤ)*z) by ring]
    omega
  · simp [hz]
  · exact add_nonneg (Int.ediv_nonneg (mul_nonneg (mul_nonneg (by omega) hz.le)
      (by omega)) (by decide)) (mul_nonneg (by omega) hz.le)


lemma e_adj (A B : ℕ) (z : ℤ) (hb : B ≤ A) :
    (e A B (z+1) : ℤ) = e A B z + A*z+B := by
  rw [e_cast _ _ _ hb, e_cast _ _ _ hb]
  rw [show (A:ℤ)*(z+1)*(z+1-1)=A*z*(z-1)+A*z*2 by ring, Int.add_mul_ediv_right _ _ (by decide)]
  ring

lemma sign_adj (z : ℤ) : (-1:PS)^(z+1).natAbs = -((-1:PS)^z.natAbs) := by
  by_cases h : 0 ≤ z
  · rw [show (z+1).natAbs = z.natAbs+1 by omega, pow_succ, mul_neg_one]
  · rw [show z.natAbs = (z+1).natAbs+1 by omega, pow_succ, mul_neg_one, neg_neg]

lemma s_left (A B n : ℕ) (z : ℤ) (hb : B ≤ A) (hz : z ≤ (n:ℤ)+1) :
    X^(A*n+B)*s A B (z-1) = -(X^(A*((n:ℤ)+1-z).toNat)*s A B z) := by
  have adj : (e A B z:ℤ) = e A B (z-1)+(A:ℤ)*(z-1)+B := by
    simpa using e_adj A B (z-1) hb
  have h : A*n+B+e A B (z-1) = A*((n:ℤ)+1-z).toNat + e A B z :=
    Int.ofNat_inj.mp (by
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
        Int.toNat_of_nonneg (by omega),adj]
      ring)
  have hsgn : (-1:PS)^z.natAbs = -((-1:PS)^(z-1).natAbs) := by simpa using sign_adj (z-1)
  rw [s,s,mul_left_comm,mul_left_comm (X^_) _ (X^_),← pow_add,← pow_add,h,hsgn,neg_mul,neg_neg]

lemma s_right (A B m : ℕ) (z : ℤ) (hb : B ≤ A) (hz : -(m:ℤ)-1 ≤ z) :
    X^(A*(m+1)-B)*s A B (z+1) = -(X^(A*((m:ℤ)+1+z).toNat)*s A B z) := by
  have adj := e_adj A B z hb
  have h : A*(m+1)-B+e A B (z+1) = A*((m:ℤ)+1+z).toNat + e A B z :=
    Int.ofNat_inj.mp (by
      rw [Nat.cast_add,Nat.cast_sub (hb.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))),
        Nat.cast_mul,Nat.cast_add,Nat.cast_succ,Nat.cast_mul,
        Int.toNat_of_nonneg (by omega),adj]
      ring)
  rw [s,s,mul_left_comm,mul_left_comm (X^_) _ (X^_),← pow_add,← pow_add,h,sign_adj,neg_mul]

lemma f_ne (n A : ℕ) (ha : 0<A) : f n A ≠ 0 :=
  fun h => by simpa [f_cc _ _ ha] using congrArg constantCoeff h

theorem w_left (A B n m : ℕ) (z : ℤ) (ha : 0<A) (hb : B≤A) :
    w A B (n+1) m z = w A B n m z - X^(A*n+B)*w A B n m (z-1) := by
  by_cases h : -(m:ℤ) ≤ z ∧ z ≤ n+1
  · apply mul_right_cancel₀ (mul_ne_zero (f_ne ((n:ℤ)+1-z).toNat A ha)
      (f_ne ((m:ℤ)+z).toNat A ha))
    have he := w_clearR A B n m (z-1) ha (by omega)
    rw [show (n:ℤ)-(z-1)=n+1-z by omega, show (m:ℤ)+1+(z-1)=m+z by omega] at he
    rw [← Nat.cast_succ, w_clear _ _ _ _ _ ha (by omega), Nat.cast_succ, sub_mul,
      w_clearL _ _ _ _ _ ha h, mul_assoc (X^_), he, ← mul_assoc (X^_), ← mul_assoc (X^_),
      s_left _ _ _ _ hb h.2]
    rw [show n+1+m=n+m+1 by omega,fsucc,
      show n+m+1=((n:ℤ)+1-z).toNat+((m:ℤ)+z).toNat by omega, mul_add A, pow_add]
    ring
  · simp only [w_zero A B (n+1) m z (by omega),w_zero A B n m z (by omega),
      w_zero A B n m (z-1) (by omega),mul_zero,sub_zero]

theorem w_right (A B n m : ℕ) (z : ℤ) (ha : 0<A) (hb : B≤A) :
    w A B n (m+1) z = w A B n m z - X^(A*(m+1)-B)*w A B n m (z+1) := by
  by_cases h : -(m:ℤ)-1 ≤ z ∧ z ≤ n
  · apply mul_right_cancel₀ (mul_ne_zero (f_ne ((n:ℤ)-z).toNat A ha)
      (f_ne ((m:ℤ)+1+z).toNat A ha))
    have he := w_clearL A B n m (z+1) ha (by omega)
    rw [show (n:ℤ)+1-(z+1)=n-z by omega, show (m:ℤ)+(z+1)=m+1+z by omega] at he
    rw [← Nat.cast_succ, w_clear _ _ _ _ _ ha (by omega), Nat.cast_succ, sub_mul,
      w_clearR _ _ _ _ _ ha h, mul_assoc (X^_), he, ← mul_assoc (X^_), ← mul_assoc (X^_),
      s_right _ _ _ _ hb h.1]
    rw [← Nat.add_assoc,fsucc,
      show n+m+1=((m:ℤ)+1+z).toNat+((n:ℤ)-z).toNat by omega, mul_add A, pow_add]
    ring
  · simp only [w_zero A B n (m+1) z (by omega),w_zero A B n m z (by omega),
      w_zero A B n m (z+1) (by omega),mul_zero,sub_zero]
end
end MST87.Euler

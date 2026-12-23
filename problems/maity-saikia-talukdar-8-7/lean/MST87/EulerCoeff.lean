import MST87.EulerBase
import Mathlib.Data.Int.Interval
namespace MST87.Euler
noncomputable section
open PowerSeries Finset

lemma e_bound (A B k : ℕ) (z : ℤ) (ha : 0<A) (hb : B≤A) (hk : e A B z ≤ k) :
    -(k:ℤ)-1 ≤ z ∧ z ≤ k+1 := by
  have hh : (A:ℤ)*z*(z-1)/2 + B*z ≤ k := by
    rw [← e_cast A B z hb]
    exact_mod_cast hk
  by_cases h : z < -(k:ℤ)-1
  · have h1 : (A:ℤ)*z ≤ z := by
      simpa using mul_le_mul_of_nonpos_right (show (1:ℤ) ≤ A by omega) (show z≤0 by omega)
    have h2 : -2*(z+1) ≤ (A:ℤ)*z*(z+1) := mul_le_mul_of_nonpos_right (by omega) (by omega)
    have h3 : (A:ℤ)*z ≤ (B:ℤ)*z := mul_le_mul_of_nonpos_right (by omega) (by omega)
    rw [show (A:ℤ)*z*(z-1)=A*z*(z+1)-2*((A:ℤ)*z) by ring] at hh
    omega
  · by_cases h2 : (k:ℤ)+1 < z
    · have h3 : z ≤ (A:ℤ)*z := le_mul_of_one_le_left (by omega) (by omega)
      have hp : 2*(z-1) ≤ (A:ℤ)*z*(z-1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hn : 0 ≤ (B:ℤ)*z := mul_nonneg (by omega) (by omega)
      omega
    · omega

open KS.Jacobi
lemma fac_agree {A k n : ℕ} (ha : 0<A) (hn : k ≤ n) : Agree k (f n A) (F A) :=
  fun _ hi => (F_stable ha (hi.trans hn)).symm

lemma agree_cancel {A k r t : ℕ} (ha : 0<A) (hr : k ≤ r) (ht : k ≤ t) :
    Agree k (F A * F A * invOfUnit (f r A * f t A) 1) 1 := by
  have h := ((fac_agree ha hr).mul (fac_agree ha ht)).mul
    (Agree.refl (invOfUnit (f r A * f t A) 1))
  rw [mul_invOfUnit _ _ (by simp [f_cc _ _ ha])] at h
  exact fun j hj => (h j hj).symm

lemma agree_tail (A N k : ℕ) (z : ℤ) (ha : 0<A) (hk : 3*k+3 ≤ N)
    (hz : -(k:ℤ)-1 ≤ z ∧ z ≤ k+1) :
    Agree k (f (N+N) A * invOfUnit (f ((N:ℤ)-z).toNat A * f ((N:ℤ)+z).toNat A) 1 * F A) 1 := by
  have h := ((fac_agree (n:=N+N) (k:=k) ha (by omega)).mul (Agree.refl (F A))).mul
    (Agree.refl (invOfUnit (f ((N:ℤ)-z).toNat A * f ((N:ℤ)+z).toNat A) 1))
  rw [mul_right_comm]
  exact fun j hj => (h j hj).trans (agree_cancel (r:=((N:ℤ)-z).toNat)
    (t:=((N:ℤ)+z).toNat) (k:=k) ha (by omega) (by omega) j hj)

theorem coeff_w (A B N k : ℕ) (z : ℤ) (ha : 0<A) (hb : B≤A)
    (hk : 3*k+3 ≤ N) (hz : z∈Finset.Icc (-(N:ℤ)) N) :
    coeff k (w A B N N z * F A) = if k=e A B z then (-1:ℤ)^z.natAbs else 0 := by
  rw [w,if_pos (mem_Icc.mp hz),mul_assoc (s _ _ _),mul_assoc (s _ _ _),s,
    show (-1:PS)^z.natAbs = C ((-1:ℤ)^z.natAbs) by simp,
    mul_assoc (C _),coeff_C_mul,coeff_X_pow_mul']
  by_cases h : e A B z ≤ k
  · rw [if_pos h, ← KS.cf, agree_tail A N k z ha hk (e_bound A B k z ha hb h) _
      (Nat.sub_le _ _), KS.cf, coeff_one]
    simp [show k-e A B z=0 ↔ k=e A B z by omega, mul_ite]
  · simp [h,show k ≠ e A B z by omega]
end
end MST87.Euler

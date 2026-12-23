import MST87.Base
import KS.ProdGauss
import Mathlib.RingTheory.PowerSeries.Substitution

namespace MST87
noncomputable section
open PowerSeries Finset KS.Jacobi
open scoped Classical

def stretch (d : ℕ) (hd : 0 < d) : PS →+* PS :=
  (substAlgHom (R := ℤ) (HasSubst.X_pow (R := ℤ) hd.ne')).toRingHom

theorem stretch_X (d : ℕ) (hd : 0 < d) : stretch d hd X = X^d :=
  substAlgHom_X (HasSubst.X_pow hd.ne')

theorem coeff_stretch (d : ℕ) (hd : 0 < d) (p : PS) (n : ℕ) :
    coeff n (stretch d hd p) = if d ∣ n then coeff (n/d) p else 0 := by
  rw [show stretch d hd p = PowerSeries.subst ((X : PS) ^ d) p from
      congrFun (coe_substAlgHom (R:=ℤ) (HasSubst.X_pow (R:=ℤ) hd.ne')) p, coeff_subst' (HasSubst.X_pow hd.ne'),
    finsum_eq_single _ (n/d)]
  · simp only [← pow_mul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm (a:=n), Nat.mul_div_eq_iff_dvd]
  · exact fun x hx => by simp [← pow_mul, coeff_X_pow, show n ≠ d*x from
      fun e => hx (e.symm ▸ (Nat.mul_div_cancel_left x hd).symm)]

theorem F_stable {d n N : ℕ} (hd : 0 < d) (h : n ≤ N) :
    coeff n (F d) = coeff n (f N d) := by
  induction N, h using Nat.le_induction with
  | base => exact coeff_mk _ _
  | succ N h ih =>
    rw [ih, f, f, prod_range_succ, mul_sub, mul_one, map_sub, mul_comm _ (X ^ _),
      coeff_X_pow_mul', if_neg (not_le.mpr <| lt_of_lt_of_le (Nat.lt_succ_of_le h)
        (Nat.le_mul_of_pos_left _ hd)), sub_zero]

theorem stretch_f (d : ℕ) (hd : 0 < d) (N s : ℕ) :
    stretch d hd (f N s) = f N (d*s) := by
  simp only [f, map_prod, map_sub, map_one, map_pow, stretch_X, ← pow_mul, Nat.mul_assoc]

theorem stretch_F (d : ℕ) (hd : 0 < d) (s : ℕ) (hs : 0 < s) :
    stretch d hd (F s) = F (d*s) := by
  ext n
  rw [F_stable (Nat.mul_pos hd hs) (le_refl n), ← stretch_f d hd,
    coeff_stretch, coeff_stretch, F_stable hs (Nat.div_le_self n d)]
end
end MST87

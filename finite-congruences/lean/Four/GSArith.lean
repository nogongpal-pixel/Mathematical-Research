import Four.GSParams
import Mathlib.Algebra.Ring.Int.Parity

/-! Arithmetic of the signed Guo–Schlosser parameters. -/
namespace Four.GS

variable {d n D M m l : ℕ} {r : ℤ}

/-- The stated assumptions give all the data for both truncations. -/
theorem params (hd : 5 ≤ d) (ho : Odd d) (hr : Odd r) (hrd : r ≤ (d:ℤ)-4)
    (hc : Nat.Coprime d r.natAbs) (hn : (d:ℤ)-r ≤ 2*n) (hv : (d:ℤ) ∣ 2*n+r) :
    ∃ D M m l : ℕ, Params d n D M m l r := by
  obtain ⟨L, hL⟩ := hv
  have hp : (1 : ℤ) ≤ L := Int.le_of_mul_le_mul_left (by omega) (by omega : 0 < (d:ℤ))
  have hprod : ((d * L.toNat : ℕ) : ℤ) = 2*n+r :=
    (Nat.cast_mul _ _).trans ((congrArg ((d:ℤ) * ·) (Int.toNat_of_nonneg (by omega))).trans hL.symm)
  have hr₂ := Int.odd_iff.mp hr
  have hprododd : Odd (d * L.toNat) := Nat.odd_iff.mpr (by omega)
  obtain ⟨b, hb⟩ := (Nat.odd_mul.mp hprododd).2
  have hd₂ := Nat.odd_iff.mp ho
  let a := (d-5)/2
  let E := (((d:ℤ)-r-2)/2).toNat
  have ha : d = 2*a+5 := by omega
  have hE : 2*(E:ℤ) = d-r-2 := by omega
  have hs : d * L.toNat = 2 * (d*b) + d := by rw [hb, mul_add, mul_one, mul_left_comm]
  have hj : d*b = (2*a+3)*b + 2*b := by rw [← add_mul, show 2*a+3+2=d by omega]
  let N := E + (2*a+3)*b
  have hN : N + (2*b+1) = n := by omega
  have hL' : (d:ℤ) * (↑(2*b+1 : ℕ)) = 2*n+r := by rw [← hb, ← Nat.cast_mul, hprod]
  have hmul : (d:ℤ)*N + (d:ℤ)*(↑(2*b+1 : ℕ)) = (d:ℤ)*n := by
    rw [← mul_add, ← Nat.cast_add, hN]
  have hstop : r + (d:ℤ)*N = ((d-2:ℕ):ℤ)*n := by
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_two, sub_mul]
    omega
  have hdg := Nat.gcd_dvd_left d n
  have hng := Nat.gcd_dvd_right d n
  have hgr : ((Nat.gcd d n):ℤ) ∣ r :=
    (show (d:ℤ) * L - 2*n = r by omega) ▸
      Int.dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdg) L)
        (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hng) 2)
  have hg : Nat.gcd d n ∣ r.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hgr
  have hdn : Nat.Coprime d n :=
    Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp
      (show Nat.gcd d n ∣ 1 from (Nat.coprime_iff_gcd_eq_one.mp hc) ▸ Nat.dvd_gcd hdg hg))
  exact ⟨E, N, a, b, ha, hd, ho, hc, hdn, by omega, by omega, by omega, hL', hE, hN, rfl, hstop⟩

/-- The exponents and cutoffs are exactly the ones in the statement. -/
theorem Params.formulas (a : Params d n D M m l r) :
    D = (((d:ℤ)-r-2)/2).toNat ∧ M = n - ((2*(n:ℤ)+r)/d).toNat := by
  rw [← a.hD, ← a.hL, Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0),
    Int.mul_ediv_cancel_left _ (by have := a.low; omega : (d:ℤ) ≠ 0)]
  have := a.hM
  omega

end Four.GS

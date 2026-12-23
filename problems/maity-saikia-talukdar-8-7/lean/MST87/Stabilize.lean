import MST87.Series

/-!
The coefficient of degree n is independent of the common factor cutoff N ≥ n.
The argument takes place modulo X^(n+1).
-/
namespace MST87
noncomputable section
open PowerSeries

def T (N : ℕ) : PS := f N 3 * invOfUnit (f N 1 * f N 2) 1

private lemma ccf (N d : ℕ) (hd : d ≠ 0) : constantCoeff (f N d) = 1 := by
  simp [f, map_prod, hd]

theorem T_clear (N : ℕ) : T N * (f N 1 * f N 2) = f N 3 := by
  rw [T, mul_assoc, mul_comm (invOfUnit _ _), mul_invOfUnit _ _ (by simp [ccf]), mul_one]

private def modulus (n : ℕ) : Ideal PS := Ideal.span {(X:PS)^(n+1)}
private def red (n : ℕ) := Ideal.Quotient.mk (modulus n)

private lemma red_f {n N d : ℕ} (h : n ≤ N) (hd : 0 < d) :
    red n (f N d) = red n (f n d) := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    have hx : red n ((X : PS)^(d*(N+1))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mem_span_singleton.mpr <|
        pow_dvd_pow _ ((Nat.succ_le_succ h).trans (Nat.le_mul_of_pos_left _ hd))
    rw [f, Finset.prod_range_succ, map_mul, map_sub, hx, map_one, sub_zero, mul_one, ← f, ih]

private lemma red_coeff {n : ℕ} {x y : PS} (h : red n x = red n y) :
    coeff n x = coeff n y :=
  sub_eq_zero.mp <| by
    rw [← map_sub]
    exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)) n
      (Nat.lt_succ_self _)

private lemma red_inv {n : ℕ} {x y : PS} (hx : constantCoeff x = 1)
    (hy : constantCoeff y = 1) (h : red n x = red n y) :
    red n (invOfUnit x 1) = red n (invOfUnit y 1) :=
  left_inv_eq_right_inv (a := red n x)
    (by rw [← map_mul, invOfUnit_mul _ _ hx, map_one])
    (by rw [h, ← map_mul, mul_invOfUnit _ _ hy, map_one])

private lemma red_div {n : ℕ} {a b x y : PS} (hx : constantCoeff x = 1)
    (hy : constantCoeff y = 1) (hab : red n a = red n b) (hxy : red n x = red n y) :
    coeff n (a * invOfUnit x 1) = coeff n (b * invOfUnit y 1) :=
  red_coeff (by rw [map_mul, map_mul, hab, red_inv hx hy hxy])

theorem T_stable (n N : ℕ) (h : n ≤ N) : coeff n (T N) = coeff n (T n) :=
  red_div (by simp [ccf]) (by simp [ccf]) (by simp [red_f h]) (by simp [red_f h])

theorem J_stable (n N : ℕ) (h : n ≤ N) : coeff n (J N) = coeff n (J n) :=
  red_div (by simp [ccf]) (by simp [ccf]) (by simp [red_f h]) (by simp [red_f h])

theorem A_stable (n N : ℕ) (h : n ≤ N) : coeff n (A N) = coeff n (A n) :=
  red_div (by simp [ccf]) (by simp [ccf]) (by simp [red_f h]) (by simp [red_f h])

end
end MST87

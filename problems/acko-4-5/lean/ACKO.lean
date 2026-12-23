import ACKO.Theta
import ACKO.Limit
import ACKO.Positive

/-!
# Andrews–Chan–Kim–Osburn (4.5)

The counts are the coefficients of the two series in §3 of arXiv:1309.0381v2.
The integer argument named k is the index in the conjecture. We also allow n = 0.
-/
namespace ACKO
open KS KS.Jacobi PowerSeries
noncomputable section

lemma Z_limit (h n : ℕ) (hh : n < h) : Agree n (Z h) ((1-q)*P) := by
  have a := Stab.add (Agree.refl 1) (Stab.cut hh)
  have b := Stab.add (Agree.refl 1) (Stab.cut (n := n) (s := h+1) (by omega))
  have c := (Stab.cut (n := n) (s := h+2) (by omega)).mul (Agree.refl (YY (h+1)))
  have y : Agree n (YY h) ((1-q)*P) :=
    fun i hi => ((Stab.y h (n+1) (by omega : n < n+1)) i hi).trans
      (Y_limit h (n+1) n hh (by omega) i hi)
  simpa only [Z, add_zero, one_mul, zero_mul] using (a.mul b).mul (Stab.add y c)

theorem Z_value (h : ℕ) (hh : 0 < h) : Z h = (1-q)*P := by
  ext n
  rw [Z_iter h n hh]
  exact Z_limit (h+n) n (by omega) n le_rfl

/-- Coefficient form of the positive expansion. The upper bound n is inclusive. -/
theorem positive_expansion (k n : ℕ) (hk : 0 < k) :
    A pbar k n - B pbar k n = cf n (D (2*k-1) (n+1)) := by
  rw [R_coeff Z_value k n hk, R_eq Z_value k n hk, DD, cf, coeff_mk]

theorem strict_iff (k n : ℕ) (hk : 0 < k) :
    B pbar k n < A pbar k n ↔ 2*k-1 ≤ n := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨a,b⟩ := below pbar k n hk (by omega)
    omega
  · intro h
    apply sub_pos.mp
    rw [positive_expansion k n hk]
    exact D_pos _ _ _ (by omega) (by omega) h

/-- Equation (4.5) for the defining sums, with no lower bound on n. -/
theorem acko_4_5 (k n : ℕ) (hk : 0 < k) : B pbar k n ≤ A pbar k n := by
  by_cases h : 2*k-1 ≤ n
  · exact ((strict_iff k n hk).mpr h).le
  · obtain ⟨a,b⟩ := below pbar k n hk (by omega)
    omega

theorem equality_iff (k n : ℕ) (hk : 0 < k) :
    A pbar k n = B pbar k n ↔ n < 2*k-1 := by
  have a := acko_4_5 k n hk
  have b := strict_iff k n hk
  omega

end
end ACKO

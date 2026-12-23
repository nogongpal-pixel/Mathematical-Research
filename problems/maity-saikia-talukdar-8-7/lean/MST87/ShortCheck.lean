import MST87.PackCorrect
import MST87.PackBound

namespace MST87
noncomputable section
open PowerSeries Packed

private theorem recover_short (i : ℕ) (hi : i < 1118) (hz : digit pr i = 0) :
    coeff i (PF 1117 1 ^ 14 * PF 372 3 ^ 3) ≡ 0 [ZMOD 4] := by
  have H : ∀ k < i, 0 ≤ mainPoly.coeff k ∧ mainPoly.coeff k < radix :=
    fun k hk => by rw [← Polynomial.coeff_coe, mainPoly_cast] ; exact PF_bound k (by omega)
  have h := digit_recover radix (pow_pos (by decide : (0:ℤ)<2) width) mainPoly i Packed.length
    hi H pr (by rw [← cap_value] ; exact rep_main)
  simpa only [← Polynomial.coeff_coe (φ:=mainPoly), mainPoly_cast] using
    (h.of_dvd (show (4:ℤ) ∣ radix from pow_dvd_pow (2:ℤ) (show 2 ≤ width by decide))).trans
      (digit_value pr i hz)

theorem shortCheck (n B : ℕ) (hn : n ≤ 22) (hB : B=18 ∨ B=32 ∨ B=39) :
    coeff (49*n+B) (PF 1117 1 ^ 14 * PF 372 3 ^ 3) ≡ 0 [ZMOD 4] :=
  recover_short _ (by omega) (checked pr 23 n B check_ok (by omega) hB)
end
end MST87

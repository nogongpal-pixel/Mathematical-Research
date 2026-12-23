import MST87.PackBase
import MST87.Stretch
namespace MST87
open PowerSeries KS.Jacobi
noncomputable section

def smallForm : PS := F 1^14 * F 3^3

lemma P_difference (d N : ℕ) : (4:PS) ∣ PF N d - f N d := by
  induction N with
  | zero => simp [PF,f]
  | succ n ih =>
    have h : PF (n+1) d = PF n d * (1+3*X^(d*(n+1))) := Finset.prod_range_succ _ _
    have e : f (n+1) d = f n d * (1-X^(d*(n+1))) := Finset.prod_range_succ _ _
    rw [h,e]
    rw [show PF n d * (1+3*X^(d*(n+1))) - f n d * (1-X^(d*(n+1))) =
        (PF n d - f n d) * (1+3*X^(d*(n+1))) + 4 * (f n d * X^(d*(n+1))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_right _ _)

theorem F_shortcut (d n N : ℕ) (hd : 0 < d) (h : n < d*(N+1)) :
    Agree n (F d) (f N d) := by
  intro k hk
  by_cases H : k ≤ N
  · exact F_stable hd H
  · change coeff k (F d) = coeff k (f N d)
    rw [F_stable hd (le_refl k)]
    have large : ∀ j ≥ N, coeff k (f j d) = coeff k (f N d) := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have l : d*(N+1) ≤ d*(j+1) := Nat.mul_le_mul_left d (Nat.succ_le_succ hj)
        rw [show f (j+1) d = f j d * (1-X^(d*(j+1))) from Finset.prod_range_succ _ _,
          mul_sub,mul_one,map_sub,mul_comm _ (X ^ _), coeff_X_pow_mul',if_neg (by omega),sub_zero,ih]
    exact large k (by omega)

theorem smallCompare (n : ℕ) (hn : n ≤ 1117) :
    coeff n smallForm ≡ coeff n (PF 1117 1 ^ 14 * PF 372 3 ^ 3) [ZMOD 4] := by
  have exactForm : coeff n smallForm = coeff n (f 1117 1 ^ 14 * f 372 3 ^ 3) :=
    (((F_shortcut 1 1117 1117 (by decide) (by decide)).pow 14).mul
      ((F_shortcut 3 1117 372 (by decide) (by decide)).pow 3)) n hn
  let π := Ideal.Quotient.mk (Ideal.span {(4:PS)})
  have e (d N : ℕ) : π (PF N d) = π (f N d) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (P_difference d N))
  have he : π (PF 1117 1 ^ 14 * PF 372 3 ^ 3) = π (f 1117 1 ^ 14 * f 372 3 ^ 3) := by
    simp only [map_mul,map_pow,e]
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  rw [exactForm, Int.modEq_iff_dvd, ← map_sub,hz,← map_ofNat (PowerSeries.C (R := ℤ)) 4, coeff_C_mul]
  exact dvd_mul_right _ _

end
end MST87

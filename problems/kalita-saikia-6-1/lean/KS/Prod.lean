import KS.ProdDiv

/-!
The expansion of the product P in the maximal exponent needed by
the two congruences. All series have integral coefficients.
-/
namespace KS
open Finset PowerSeries Jacobi
noncomputable section

namespace Jacobi

/-- E is the second elementary symmetric polynomial in y(1),...,y(n).
U collects the terms divisible by 4³. -/
lemma expand_aux (n : ℕ) : ∃ E U : Series, Y n ^ 2 - W n + Y n = 2*E ∧
    (∏ i ∈ range n, pFactor (i+1)) = 1+4*Y n+16*E+64*U := by
  induction n with
  | zero => exact ⟨0,0,by simp [Y,W]⟩
  | succ n ih =>
    obtain ⟨E,U,hE,hU⟩ := ih
    refine ⟨E + Y n * y (n+1), U*pFactor (n+1) + E*y (n+1), ?_, ?_⟩
    · have hy : Y (n+1) = Y n + y (n+1) := sum_range_succ _ _
      have hw : W (n+1) = W n + weighted (n+1) := sum_range_succ _ _
      rw [hy,hw,weighted_eq (Nat.succ_pos _)]
      linear_combination hE
    · have hy : Y (n+1) = Y n + y (n+1) := sum_range_succ _ _
      rw [prod_range_succ, hU, hy, pFactor]
      ring

lemma expand (n : ℕ) : ∃ U : Series,
    (∏ i ∈ range n, pFactor (i+1)) - (1+4*Y n+8*(Y n^2-W n+Y n)) = 64*U := by
  obtain ⟨E,U,hE,hU⟩ := expand_aux n
  exact ⟨U, by rw [hU,hE]; ring⟩

theorem coeff_num_mul (n : ℕ) (c : ℕ) (f : Series) :
    cf n (c * f) = c * cf n f := by
  rw [cf, cf, ← coeff_C_mul, map_natCast]

end Jacobi

theorem P_expand : (64 : Series) ∣ P - (1 + 4*D + 8*(D^2-L+D)) := by
  choose U hU using expand
  refine ⟨mk (fun n => cf n (U n)), ?_⟩
  ext n
  have h := congrArg (cf n) (hU n)
  have hY := Y_agree n n (le_refl n)
  have hW := W_agree n n (le_refl n)
  have h2 := (Y_agree n).pow 2 n (le_refl n)
  have h4 (f : Series) : coeff n (4*f) = 4 * coeff n f := by
    simpa only [cf,Nat.cast_ofNat] using coeff_num_mul n 4 f
  have h8 (f : Series) : coeff n (8*f) = 8 * coeff n f := by
    simpa only [cf,Nat.cast_ofNat] using coeff_num_mul n 8 f
  have h64 (f : Series) : coeff n (64*f) = 64 * coeff n f := by
    simpa only [cf,Nat.cast_ofNat] using coeff_num_mul n 64 f
  unfold cf at h hY hW h2
  simp only [map_sub,map_add,h4,h8,h64,hY,hW,h2] at h
  simpa only [P,product,map_sub,map_add,h4,h8,h64,coeff_mk,cf] using h

end
end KS

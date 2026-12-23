import KS.Prod

/-! Fourth power of the product, with an explicit integral remainder. -/
namespace KS

private lemma fourth_aux (v : Series) :
    (1 + 4*v)^4 = 1 + 16*v + 96*v^2 + 128 * (2*v^3 + 2*v^4) := by
  ring

private lemma fourth_error (w : Series)
    (hw : P - (1 + 4*D + 8*(D^2-L+D)) = 64*w) :
    (128 : Series) ∣ P^4 - (1 + 48*D - 32*L) := by
  let y := D^2-L+D + 8*w
  let v := D+2*y
  have hv : P = 1 + 4*v := by
    dsimp [v, y]
    linear_combination hw
  refine ⟨D^2 + 2*w + 3*D*y + 3*y^2 + (2*v^3 + 2*v^4), ?_⟩
  rw [hv,fourth_aux]
  change 1 + 16*(D+2*y) + 96*(D+2*y)^2 + 128*(2*v^3+2*v^4) - _ = _
  have hy : y = D^2-L+D + 8*w := rfl
  linear_combination 32 * hy

theorem quartic : (128 : Series) ∣ F^4 - ((1+2*A)^4 + 48*D -32*L) := by
  obtain ⟨w,hw⟩ := P_expand
  obtain ⟨r,hr⟩ := fourth_error w hw
  let h := A + 3*A^2 + 4*A^3 + 2*A^4
  have he : (1+2*A)^4 = 1+8*h := by dsimp [h]; ring
  refine ⟨(1+2*A)^4*r + h*(3*D-2*L), ?_⟩
  rw [F_factor, mul_pow, sub_eq_iff_eq_add.mp hr, he]
  ring

end KS

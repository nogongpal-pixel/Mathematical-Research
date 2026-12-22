import A3.LogForms

namespace A3.Alphabet

private def pt (u v w : ℚ) : Fin 3 → ℚ := ![u,v,w]

@[simp] private theorem pt0 (u v w : ℚ) : pt u v w 0 = u := rfl
@[simp] private theorem pt1 (u v w : ℚ) : pt u v w 1 = v := rfl
@[simp] private theorem pt2 (u v w : ℚ) : pt u v w 2 = w := rfl

private theorem sum9 (f : Fin 9 → ℚ) : (∑ i, f i) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
  simp [Fin.sum_univ_succ]

private theorem regA : Regular (pt 2 2 3) := by
  intro i
  fin_cases i <;> norm_num [eval_letter, letter]

private theorem regB : Regular (pt (-2) 3 2) := by
  intro i
  fin_cases i <;> norm_num [eval_letter, letter]

private theorem regC : Regular (pt (-2) 3 3) := by
  intro i
  fin_cases i <;> norm_num [eval_letter, letter]

set_option maxHeartbeats 4000000 in
/-- Independence of the nine logarithmic differentials over the constant
field. Their three components at three regular points already suffice. -/
theorem dlog_independent (c : Fin 9 → ℚ)
    (h : ∀ (a : Fin 3 → ℚ), Regular a → ∀ r : Fin 3, ∑ i : Fin 9, dlog a i r * c i = 0) :
    c = 0 := by
  have h0 := h _ regA 0
  have h1 := h _ regA 1
  have h2 := h _ regA 2
  have h3 := h _ regB 0
  have h4 := h _ regB 1
  have h5 := h _ regB 2
  have h6 := h _ regC 0
  have h7 := h _ regC 1
  have h8 := h _ regC 2
  norm_num [sum9, dlog, eval_letter, eval_du, eval_dv, eval_dw, letter] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  funext i
  fin_cases i
  · change c 0 = 0
    linear_combination - h0 + 4 * h2 - 40 * h3 - 4 * h4 + 37 * h6 + 4 * h7 - 4 * h8
  · change c 1 = 0
    linear_combination -6 * h1 + 12 * h2 - 48 * h3 - 48 * h4 + 48 * h6 + 60 * h7 - 12 * h8
  · change c 2 = 0
    linear_combination -36 * h2 + 108 * h3 - 6 * h5 - 108 * h6 + 48 * h8
  · change c 3 = 0
    linear_combination 3/2 * h0 - 3 * h2 + 3 * h3 + 3 * h4 - 3/2 * h6 - 3 * h7 + 3 * h8
  · change c 4 = 0
    linear_combination 4 * h1 - 10 * h2 + 40 * h3 + 4 * h4 - 40 * h6 - 10 * h7 + 10 * h8
  · change c 5 = 0
    linear_combination -2 * h2 + 12 * h3 - 4 * h4 + 4 * h5 - 12 * h6 + 4 * h7 - 4 * h8
  · change c 6 = 0
    linear_combination 35 * h2 - 105 * h3 - 35 * h4 + 105 * h6 + 35 * h7 - 35 * h8
  · change c 7 = 0
    linear_combination 40 * h2 - 160 * h3 + 160 * h6 - 40 * h8
  · change c 8 = 0
    linear_combination -36 * h2 + 144 * h3 + 36 * h4 - 144 * h6 - 36 * h7 + 36 * h8

end A3.Alphabet

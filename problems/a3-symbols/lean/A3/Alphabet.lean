import A3.AlphabetRows

/-! Exact identification of the denominator-cleared wedge condition with
the 26 commutator relations in the adapted basis b,r,s,e,a,p,q,c,f. -/
namespace A3.Alphabet

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1024

private theorem cross_cases : ∀ i j : Fin 9,
    ((4 ≤ i ∧ j < 4) ∨ (7 ≤ i ∧ 4 ≤ j ∧ j < 7)) →
    (i = 4 ∧ j = 0) ∨
    (i = 4 ∧ j = 1) ∨
    (i = 4 ∧ j = 2) ∨
    (i = 4 ∧ j = 3) ∨
    (i = 5 ∧ j = 0) ∨
    (i = 5 ∧ j = 1) ∨
    (i = 5 ∧ j = 2) ∨
    (i = 5 ∧ j = 3) ∨
    (i = 6 ∧ j = 0) ∨
    (i = 6 ∧ j = 1) ∨
    (i = 6 ∧ j = 2) ∨
    (i = 6 ∧ j = 3) ∨
    (i = 7 ∧ j = 0) ∨
    (i = 7 ∧ j = 1) ∨
    (i = 7 ∧ j = 2) ∨
    (i = 7 ∧ j = 3) ∨
    (i = 7 ∧ j = 4) ∨
    (i = 7 ∧ j = 5) ∨
    (i = 7 ∧ j = 6) ∨
    (i = 8 ∧ j = 0) ∨
    (i = 8 ∧ j = 1) ∨
    (i = 8 ∧ j = 2) ∨
    (i = 8 ∧ j = 3) ∨
    (i = 8 ∧ j = 4) ∨
    (i = 8 ∧ j = 5) ∨
    (i = 8 ∧ j = 6) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private def adapted (x : Mat) : Mat :=
  fun i j => change i (fun a => change j (fun b => x a b))

private theorem toPairs {x : Mat} (h : Rows x) : Pairs (adapted x) := by
  rcases h with ⟨h00, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25⟩
  unfold alt at *
  intro i j hij
  rcases cross_cases i j hij with
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  all_goals dsimp [adapted, act, br, change]
  · linear_combination -h16 - h17 - h18 - h19 - h20
  · linear_combination -h16 - h17 - h19 - h20 + h22 - h25
  · linear_combination h02 + h03 + h05 + h06 + h16 + h17 + h19 + h20 - h22 - h24 + h25
  · linear_combination h24
  · linear_combination h13
  · linear_combination -h04 + h13 - h18
  · linear_combination h01 + h04 - h13 - h15 + h18
  · linear_combination h15
  · linear_combination -h08 + h16 + h19 + h20
  · linear_combination -h08 - h10 + h16 + h19 + h20 - h22 + h25
  · linear_combination -h00 - h02 - h05 - h06 + h08 + h10 + h12 - h16 - h19 - h20 + h22 + h24 - h25
  · linear_combination -h12 - h24
  · linear_combination -h19
  · linear_combination -h19 - h25
  · linear_combination h05 + h06 + h19 + h20 + h25
  · linear_combination -h06 - h20
  · linear_combination -h23
  · linear_combination -h07 + h14 + h15
  · linear_combination h07 + h11 - h14 - h15 + h23
  · linear_combination h16 + h19
  · linear_combination h16 + h19 - h22 + h25
  · linear_combination -h02 - h05 - h06 - h16 - h19 - h20 + h22 + h24 - h25
  · linear_combination h20 - h24
  · linear_combination -h21
  · linear_combination h07
  · linear_combination h09 + h21

private theorem ofPairs {x : Mat} (h : Pairs (adapted x)) : Rows x := by
  have h00 := h 4 0 (by unfold cross; decide)
  have h01 := h 4 1 (by unfold cross; decide)
  have h02 := h 4 2 (by unfold cross; decide)
  have h03 := h 4 3 (by unfold cross; decide)
  have h04 := h 5 0 (by unfold cross; decide)
  have h05 := h 5 1 (by unfold cross; decide)
  have h06 := h 5 2 (by unfold cross; decide)
  have h07 := h 5 3 (by unfold cross; decide)
  have h08 := h 6 0 (by unfold cross; decide)
  have h09 := h 6 1 (by unfold cross; decide)
  have h10 := h 6 2 (by unfold cross; decide)
  have h11 := h 6 3 (by unfold cross; decide)
  have h12 := h 7 0 (by unfold cross; decide)
  have h13 := h 7 1 (by unfold cross; decide)
  have h14 := h 7 2 (by unfold cross; decide)
  have h15 := h 7 3 (by unfold cross; decide)
  have h16 := h 7 4 (by unfold cross; decide)
  have h17 := h 7 5 (by unfold cross; decide)
  have h18 := h 7 6 (by unfold cross; decide)
  have h19 := h 8 0 (by unfold cross; decide)
  have h20 := h 8 1 (by unfold cross; decide)
  have h21 := h 8 2 (by unfold cross; decide)
  have h22 := h 8 3 (by unfold cross; decide)
  have h23 := h 8 4 (by unfold cross; decide)
  have h24 := h 8 5 (by unfold cross; decide)
  have h25 := h 8 6 (by unfold cross; decide)
  dsimp [adapted, act, br, change] at h00 h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
  constructor <;> unfold alt
  · linear_combination -h09 - h10 - h11 + h20 + h21 + h22
  · linear_combination h05 + h06 + h07
  · linear_combination h03 - h13 - h14 - h20 - h21
  · linear_combination h01 + h02 + h03 + h20 + h21 + h22
  · linear_combination h00 - h01 + h04 - h05 + h19 - h20
  · linear_combination h13 + h14 + h15
  · linear_combination -h03 - h15 - h22
  · linear_combination h24
  · linear_combination h03 - h08 + h19 + h22
  · linear_combination h23 + h25
  · linear_combination h08 - h09 - h19 + h20
  · linear_combination h16 + h17 + h18
  · linear_combination -h03 - h11
  · linear_combination h04
  · linear_combination -h07 + h17 + h24
  · linear_combination h07
  · linear_combination h12 + h19
  · linear_combination -h01 - h03 - h20 - h22
  · linear_combination -h00 + h01 - h19 + h20
  · linear_combination -h12
  · linear_combination h03 + h22
  · linear_combination -h23
  · linear_combination h12 - h13 + h19 - h20
  · linear_combination -h16
  · linear_combination h03
  · linear_combination h12 - h13

/-- The original polynomial two-form equations and the adapted
commutator equations have exactly the same kernel in every pair of slots. -/
theorem wedge_iff (x : Mat) :
    Wedge x ↔ Pairs (fun i j => change i (fun a => change j (fun b => x a b))) :=
  ⟨fun w => toPairs w.rows, fun h => (ofPairs h).wedge⟩

end A3.Alphabet

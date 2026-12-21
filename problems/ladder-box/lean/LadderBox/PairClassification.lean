import LadderBox.PairPolynomials

/-! # Classifying actual per-site two-gap differences -/

noncomputable section
namespace LadderBox.OrderedGaps
open Finset
variable {n k p : ℕ} {i : Fin n} {a b : Gap n} {r : PairRow}
  {x : ℝ} {t : Option (Fin n) → ℝ}

theorem pair_orientation {a b c d : Gap n} (hab : a ≠ b)
    (h : ({a,b} : Finset (Gap n)) = {c,d}) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  have ha : a = c ∨ a = d := by simpa using (show a ∈ ({c,d} : Finset (Gap n)) by rw [← h]; simp)
  have hb : b = c ∨ b = d := by simpa using (show b ∈ ({c,d} : Finset (Gap n)) by rw [← h]; simp)
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact (hab (h1.trans h2.symm)).elim
  · exact .inl ⟨h1,h2⟩
  · exact .inr ⟨h1,h2⟩
  · exact (hab (h1.trans h2.symm)).elim

private theorem shape_determined {d e : RowShape}
    (h : leftGap d i ≠ rightGap d i)
    (he : ({leftGap d i, rightGap d i} : Finset (Gap n)) = {leftGap e i, rightGap e i}) :
    d = e := by
  have ho := pair_orientation h he
  cases d <;> cases e <;> simp [leftGap, rightGap, previousSite, followingSite, Fin.ext_iff] at h ho ⊢
  all_goals omega

private def identify (k p j : ℕ) (d : RowShape) : PairRow :=
  match d with
  | .forwardF => .f1aF
  | .forwardT => if j + 2 = k then .f1aT else if j < k then .f2 else .f8m
  | .backwardF => if j < k then .f1bF else if j = k then .f4 else
      if p ≤ j then .f8a else if j = k + 1 then .f6 else .f7
  | .backwardT => if j < k then .f1bT else .f8b
  | .cross => if j < k then .f3 else if p < j then .f12 else if j = p then
      (if k = p then .f10 else .f11) else if j = k then .f5 else .f9

private theorem identify_row (hkp : k ≤ p) (h : rowSite r k p i) :
    identify k p i.val (rowShape r) = r := by
  cases r <;> simp [identify, rowShape, rowSite] at h ⊢
  all_goals first | omega | split_ifs <;> first | rfl | omega

theorem row_unique (hkp : k ≤ p) (hpn : p ≤ n) {u : PairRow}
    (hr : rowSite r k p i) (hu : rowSite u k p i) (h : rowLabels r i = rowLabels u i) :
    r = u := by
  have hs : rowShape r = rowShape u := shape_determined (row_distinct hkp hpn hr) h
  exact (identify_row hkp hr).symm.trans ((congrArg (identify k p i.val) hs).trans (identify_row hkp hu))


private theorem populated_row {s : Source n} (hs : pairSource k p i s) :
    ∃ r, rowSite r k p i ∧ rowSource r i = some s := by
  cases s with
  | base =>
    rcases hs with h | h
    · exact ⟨.f6, h, rfl⟩
    · exact ⟨.f10, h, rfl⟩
  | u j =>
    simp only [pairSource] at hs
    rcases hs with ⟨h, (rfl | h')⟩ | h | h | h | h
    · exact ⟨.f1aF,h,rfl⟩
    · refine ⟨.f1bF,?_,?_⟩
      all_goals (simp [rowSite, rowSource, previousSite, Fin.ext_iff]; omega)
    · refine ⟨.f4,?_,?_⟩
      all_goals (simp [rowSite, rowSource, previousSite, Fin.ext_iff]; omega)
    · refine ⟨.f7,?_,?_⟩
      all_goals (simp [rowSite, rowSource, previousSite, Fin.ext_iff]; omega)
    · exact ⟨.f8b,h.1,by rw [h.2]; rfl⟩
    · refine ⟨.f11,?_,?_⟩
      all_goals (simp [rowSite, rowSource, previousSite, Fin.ext_iff]; omega)
  | v j =>
    simp only [pairSource] at hs
    rcases hs with ⟨he,h, (rfl | h')⟩ | ⟨h,h',rfl⟩ | ⟨h,h',rfl⟩ | ⟨h,h',rfl⟩
    · exact ⟨.f1aT,⟨h,he⟩,rfl⟩
    · refine ⟨.f1bT,?_,?_⟩
      all_goals (simp [rowSite, rowSource, previousSite, Fin.ext_iff]; omega)
    · exact ⟨.f2,⟨h',h⟩,rfl⟩
    · exact ⟨.f5,⟨h',h⟩,rfl⟩
    · exact ⟨.f8a,⟨h,h'⟩,rfl⟩
  | uv j =>
    simp only [pairSource] at hs
    rcases hs with ⟨h,h',rfl⟩ | ⟨h,h',rfl⟩ | h
    · exact ⟨.f3,⟨h',h⟩,rfl⟩
    · exact ⟨.f8m,⟨h,h'⟩,rfl⟩
    · refine ⟨.f12,?_,?_⟩
      all_goals (simp [rowSite, rowSource, previousSite, Fin.ext_iff]; omega)

private theorem prev_labels (b : Bool) (hi : 0 < i.val) :
    forwardPair b (previousSite i) = backwardPair b i := by
  have h : followingSite (previousSite i) = i := by
    simp [followingSite, previousSite, Fin.ext_iff]
    omega
  rw [forwardPair, h, backwardPair, pair_comm]

private theorem row_source_info {s : Source n} (hkp : k ≤ p) (h : rowSite r k p i)
    (he : rowSource r i = some s) :
    s ∈ sources i ∧ pairSource k p i s ∧ sourcePair k p i s = rowLabels r i := by
  cases r <;> simp only [rowSite, rowSource, Option.some.injEq, reduceCtorEq] at h he
  all_goals first | contradiction | subst s
  all_goals refine ⟨?_,?_,?_⟩
  all_goals first
    | solve | simp [pairSource, previousSite, Fin.ext_iff, Fin.le_def] <;> omega
    | simp only [sourcePair, rowLabels, rowLeft, rowRight, rowShape, leftGap, rightGap]
      split_ifs <;> first | rfl | omega | exact prev_labels _ (by omega)

private theorem source_label {s : Source n} (hkp : k ≤ p) (h : pairSource k p i s) :
    ∃ r, rowSite r k p i ∧ rowSource r i = some s ∧ sourcePair k p i s = rowLabels r i :=
  let ⟨r,hr,he⟩ := populated_row h
  ⟨r,hr,he,(row_source_info hkp hr he).2.2⟩

theorem active_populated (hkp : k ≤ p) (h : pairActive k p i a b) :
    ∃ r, rowSite r k p i ∧ rowLabels r i = {a,b} := by
  rcases h with ⟨s, _, hs, he⟩ | ⟨hc, he⟩
  · obtain ⟨r,hr,_,hl⟩ := source_label hkp hs
    exact ⟨r,hr,hl.symm.trans he⟩
  · rcases hc with h | h | h | h
    · exact ⟨.f3,h,he⟩
    · exact ⟨.f5,h,he⟩
    · exact ⟨.f9,h,he⟩
    · exact ⟨.f10,⟨h.1.trans h.2.symm,h.2⟩,he⟩

theorem row_support_iff (hkp : k ≤ p) (hpn : p ≤ n) (h : rowSite r k p i)
    {s : Source n} (hs : s ∈ sources i) :
    support k p i s = rowLabels r i ↔ rowSource r i = some s := by
  constructor
  · intro he
    have hm := (support_card_two_iff hkp hpn hs).mp
      ((congrArg card he).trans (card_pair (row_distinct hkp hpn h)))
    obtain ⟨u,hu,hsu,hl⟩ := source_label hkp hm
    have hru : r = u := row_unique hkp hpn h hu
      (he.symm.trans ((support_eq_sourcePair hkp hpn hm).trans hl))
    exact hru.symm ▸ hsu
  · intro he
    have hv := (row_source_info hkp h he).2
    exact (support_eq_sourcePair hkp hpn hv.1).trans hv.2

private def selectedWeight (k p : ℕ) (x : ℝ) (t : Option (Fin n) → ℝ)
    (i : Fin n) (s : Option (Source n)) :=
  match s with
  | some v => bareWeight x t v / bareWeight x t (mainTerm k p i)
  | none => 0

theorem row_pairCoeff (hkp : k ≤ p) (hpn : p ≤ n) (h : rowSite r k p i)
    (ht : ∀ j, 0 < t j) (x : ℝ) :
    pairCoeff k p x t i (rowLeft r i) (rowRight r i) = rowC r x t i := by
  change (∑ s ∈ sources i, if support k p i s = rowLabels r i then
      bareWeight x t s / bareWeight x t (mainTerm k p i) else 0) = _
  trans selectedWeight k p x t i (rowSource r i)
  · cases he : rowSource r i with
    | none =>
      refine sum_eq_zero fun s hs => if_neg fun hm => ?_
      exact Option.noConfusion (he.symm.trans ((row_support_iff hkp hpn h hs).mp hm))
    | some s =>
      have hs := (row_source_info hkp h he).1
      rw [sum_eq_single_of_mem s hs (fun u hu hus => if_neg fun hm =>
        hus (Option.some.inj (((row_support_iff hkp hpn h hu).mp hm).symm.trans he))),
        if_pos ((row_support_iff hkp hpn h hs).mpr he)]
      rfl
  · cases r <;> simp [selectedWeight, rowSource, rowSite, rowC, mainTerm] at h ⊢
    all_goals split_ifs <;> first | omega | simp [bareWeight]
    all_goals first | exact div_self (ht _).ne' | rw [div_div] | rw [div_div_eq_mul_div, mul_comm]

set_option maxHeartbeats 1000000 in
theorem row_A (hkp : k ≤ p) (h : rowSite r k p i) (x : ℝ)
    (t : Option (Fin n) → ℝ) (y : Gap n → ℝ) :
    siteIncrement k p x t y i (rowLeft r i) = y (rowLeft r i) * rowA r x t i := by
  cases r <;> simp [rowSite, rowA, rowLeft, rowShape, leftGap, siteIncrement,
    singletonCoeff, singletonKind] at h ⊢
  all_goals split_ifs <;> first | omega | rfl | simp

theorem row_B (hkp : k ≤ p) (hpn : p ≤ n) (h : rowSite r k p i) (x : ℝ)
    (t : Option (Fin n) → ℝ) (y : Gap n → ℝ) :
    siteIncrement k p x t y i (rowRight r i) = y (rowRight r i) * rowB r x t i := by
  by_cases hd : rowShape r = .cross
  · cases r <;> simp [rowSite, rowB, rowRight, rowShape, rightGap, siteIncrement,
      singletonCoeff, singletonKind] at h hd ⊢
    all_goals split_ifs <;> first | omega | rfl | simp
  · have hv : (rowRight r i).2 ≠ i := by
      have hne := row_distinct hkp hpn h
      unfold rowRight rowLeft at *
      cases he : rowShape r <;> simp [he, rightGap, leftGap, ne_comm] at hd hne ⊢
      all_goals assumption
    have hz : rowB r x t i = 0 := by cases r <;> simp [rowShape, rowB] at hd ⊢
    rw [siteIncrement, if_neg hv, hz, mul_zero]

/-- At a fixed site, each valid row gives the polynomial from the
table with its two singleton logarithms subtracted. -/
theorem row_log_eq (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (ht : ∀ j, 0 < t j)
    (y : Gap n → ℝ) (h : rowSite r k p i) :
    Real.log (faceRatio k p x (t,y) i (rowLabels r i)) -
      Real.log (faceRatio k p x (t,y) i {rowLeft r i}) -
      Real.log (faceRatio k p x (t,y) i {rowRight r i}) = rowLog r x t y i := by
  have hs (a : Gap n) :
      faceRatio k p x (t,y) i {a} = 1 + siteIncrement k p x t y i a :=
    faceRatio_singleton hkp hpn hx ht y i a
  rw [rowLabels, faceRatio_pair hkp hpn hx ht y i (row_distinct hkp hpn h),
    hs, hs, row_A hkp h, row_B hkp hpn h, row_pairCoeff hkp hpn h ht]
  rfl

theorem row_log_oriented (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (ht : ∀ j, 0 < t j)
    (y : Gap n → ℝ) (h : rowSite r k p i) (he : rowLabels r i = {a,b}) :
    Real.log (faceRatio k p x (t,y) i {a,b}) -
      Real.log (faceRatio k p x (t,y) i {a}) -
      Real.log (faceRatio k p x (t,y) i {b}) = rowLog r x t y i := by
  rw [← he, ← row_log_eq hkp hpn hx ht y h]
  rcases pair_orientation (row_distinct hkp hpn h) he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · rw [sub_right_comm]

/-- Complete decomposition into the rows at site i, for arbitrary gap values.
Only the gamma variables need to be positive. -/
theorem mixed_site_rows (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (ht : ∀ j, 0 < t j)
    (y : Gap n → ℝ) (i : Fin n) (hab : a ≠ b) :
    Real.log (faceRatio k p x (t,y) i {a,b}) -
      Real.log (faceRatio k p x (t,y) i {a}) -
      Real.log (faceRatio k p x (t,y) i {b}) =
    ∑ r : PairRow, if rowSite r k p i ∧ rowLabels r i = {a,b} then rowLog r x t y i else 0 := by
  by_cases hm : ∃ r, rowSite r k p i ∧ rowLabels r i = {a,b}
  · obtain ⟨r,hr,he⟩ := hm
    rw [sum_eq_single_of_mem r (mem_univ _) (fun u _ hu => if_neg fun h =>
          hu (row_unique hkp hpn h.1 hr (h.2.trans he.symm))),
        if_pos ⟨hr,he⟩]
    exact row_log_oriented hkp hpn hx ht y hr he
  · rw [mixed_vanish hkp hpn hx ht y hab (mt (active_populated hkp) hm)]
    exact (sum_eq_zero fun r _ => if_neg (fun h => hm ⟨r,h⟩)).symm

end LadderBox.OrderedGaps
end

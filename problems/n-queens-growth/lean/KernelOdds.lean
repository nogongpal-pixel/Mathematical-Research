import KernelRule

/-! The threshold in the stopping test gives a history-independent
lower bound on inverse selection probabilities, including the last
admissible step. The same bound never exceeds (2k)^6. -/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain QueensGrowth
variable {k : Nat} (f : Density k) (c : Int) {p : List Cell} {e : Cell} {i : Nat}

theorem base_pos (hk : 0 < k) (i : Nat) (e : Cell) : 0 < base f i e := by
  have hw : 0 < width k := by unfold width; omega
  exact Nat.mul_pos (Nat.mul_pos hw (Nat.mul_pos (Nat.pow_pos hk)
    (Nat.pow_pos (Nat.mul_pos hk f.pos)))) (Nat.le_max_left _ _)

theorem den_upper (hk : 0 < k) (i : Nat) (e : Cell) : den f c i e ≤ (k*f.D)^2 := by
  have h : ∀ d, residual f c i d ≤ k*f.D := fun d => by
    have := Nat.mul_pos hk f.pos
    unfold residual; omega
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (h _) (h _)

theorem odds_le (hk : 0 < k) (i : Nat) {e : Cell} (he : e ∈ edges k) :
    floorTerm f i * den f c i e ≤ base f i e * (2*k)^6 := by
  have hi : (k-i)^2 ≤ k^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have h₁ : (width k-1)*k*f.D ≤ width k*k*(f.w e * (2*k)^3) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (f.lower e he)
  have h₂ : k*(2*k)^3 ≤ (2*k)^6 := by
    rw [show 6=3+3 by decide, Nat.pow_add]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (show k ≤ 2*k by omega)
      (by simpa using Nat.pow_le_pow_right (n := 2*k) (by omega) (by decide : 1 ≤ 3))
  have ee : max 1 (f.w e) = f.w e := Nat.max_eq_right (weight_pos f he)
  rw [base,ee,unit,coefficient]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul h₁ hi) (den_upper f c hk i e)) ?_
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ h₂)
  exact Nat.le_of_eq (by ac_rfl)

theorem odds_range (hk : 0 < k) (i : Nat) (e : Cell) :
    base f i e ≤ lower f c i e ∧ lower f c i e ≤ base f i e * (2*k)^6 := by
  have trivial : base f i e ≤ base f i e * (2*k)^6 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  unfold lower
  split
  · rename_i he
    exact ⟨Nat.le_max_left _ _,Nat.max_le.mpr ⟨trivial,odds_le f c hk i he⟩⟩
  exact ⟨Nat.le_refl _,trivial⟩

theorem guard (h : stop f c p = false) :
    floorTerm f p.length * common f c p.length ≤
      unit f * QueensChain.total (boardMoves k c (stop f c) p) (score f c p.length) := by
  have ee : boardMoves k c (stop f c) p = boardMoves k c (fun _ => false) p := by
    simp only [boardMoves,h]
  rw [ee]
  simp only [stop, Bool.or_eq_false_iff] at h
  exact Nat.le_of_not_lt (of_decide_eq_false h.2)

theorem inverse_score (hp : p ∈ (law f c).paths) (he : p[i]? = some e) :
    lower f c i e * score f c i e ≤ base f i e *
      QueensChain.total (boardMoves k c (stop f c) (p.take i)) (score f c i) := by
  have lt := (List.getElem?_eq_some_iff.mp he).choose
  have len : (p.take i).length = i := by rw [List.length_take]; omega
  have step := board_step hp he
  have avail := mem_boardMoves.mpr step
  have sum := guard f c step.1
  rw [len] at sum
  have valid := step.2.1
  have ee : max 1 (f.w e) = f.w e := Nat.max_eq_right (weight_pos f valid)
  rw [lower, if_pos valid]
  rcases Nat.le_total (floorTerm f i * den f c i e) (base f i e) with h|h
  · rw [Nat.max_eq_left h]
    exact Nat.mul_le_mul_left _ (term_le avail (score f c i))
  · rw [Nat.max_eq_right h, Nat.mul_assoc, cleared f c i valid, base, ee, Nat.mul_left_comm, Nat.mul_comm (unit f),
        Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ sum

#print axioms inverse_score
end QueensGreedy

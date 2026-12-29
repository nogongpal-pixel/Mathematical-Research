import FoldBounds

/-! The rational weights k W(e)/S on the cropped grid have exact
total k. The factor k rescales both primary and diagonal incidence
sums, including empty lines. -/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensPadding
open QueensGreedy (Density Balanced sumW primaryScore labelScore labels_sub labels_iff)

variable {k m C E H : Nat} {c : Int} {X : Matrix} {f : Density k}

theorem scaled_total (mul : f.w = fun e => k*W X c e) : sumW f = k*S k X c := by
  rw [sumW,mul,S,Nat.mul_comm k,← total_mul]
  exact total_congr fun _ _ => Nat.mul_comm _ _

theorem scaled_use (mul : f.w = fun e => k*W X c e) (d : Int) :
    QueensGreedy.load f c d = k*use k X c d := by
  rw [QueensGreedy.load,mul,use,labelScore,Nat.mul_comm k,← total_mul]
  apply total_congr
  intro e _
  split <;> simp [Nat.mul_comm]

theorem scaled_primary (mul : f.w = fun e => k*W X c e) (j : Int) :
    primaryScore (edges k) f.w j = k*primaryScore (edges k) (W X c) j := by
  rw [mul,primaryScore,primaryScore,Nat.mul_comm k,← total_mul]
  apply total_congr
  intro e _
  split <;> simp [Nat.mul_comm]

theorem unused_label (hc : c=0 ∨ c=1) {d : Int} (hd : d ∉ indices (2*k)) :
    use k X c d = 0 := by
  rw [use,labelScore]
  refine Eq.trans (total_congr (g:=fun _ => 0) ?_) (by rw [total_const,Nat.mul_zero])
  intro e he
  exact if_neg (fun h => hd (labels_sub hc he d ((labels_iff he).mpr h)))

theorem folded_density (hc : c=0 ∨ c=1) (hk : 0<k)
    (bounds : NormBounds k m C E (S k X c) H)
    (weights : ∀ e ∈ edges k, 8 ≤ W X c e ∧ W X c e ≤ 8*C)
    (primary : ∀ j ∈ indices k, let L := primaryScore (edges k) (W X c) j
      L ≤ 4*(m*C) ∧ 4*(m*C) ≤ L+E)
    (diags : ∀ d ∈ indices (2*k), use k X c d ≤ 4*(m*(C-1))) :
    ∃ f : Density k, f.D = S k X c ∧ f.w = (fun e => k*W X c e) ∧
      sumW f = k*f.D ∧ Balanced f c H := by
  let g : Density k := {
    D := S k X c
    pos := bounds.pos
    w := fun e => k*W X c e
    lower := fun e he => bounds.enough hk _ (weights e he).1 }
  have mul : g.w = fun e => k*W X c e := rfl
  refine ⟨g,rfl,mul,scaled_total mul,⟨?_,?_,?_,?_⟩⟩
  · exact fun e he => bounds.lower _ (weights e he).1
  · exact fun e he => bounds.upper _ (weights e he).2
  · intro d
    rw [scaled_use mul]
    apply bounds.slack
    by_cases hd : d ∈ indices (2*k)
    · exact diags d hd
    rw [unused_label hc hd]
    exact Nat.zero_le _
  intro j hj
  rw [scaled_primary mul]
  exact bounds.primary _ (primary j hj).1 (primary j hj).2

#print axioms folded_density
end QueensFold

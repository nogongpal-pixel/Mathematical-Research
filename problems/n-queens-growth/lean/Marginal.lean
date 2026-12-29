import HistoryMass

/-! The marginal numerator counts ordered histories containing a given
edge. Its common denominator is the number of ordered histories. -/
namespace QueensPadding
open QueensChain QueensMass

def marginal (k : Nat) (c : Int) := frequency (ordered k c)

variable {k : Nat} {c : Int} {X S : List AugEdge} {e : AugEdge}

theorem total_marginal (hc : c=0 ∨ c=1) (nd : S.Nodup)
    (sup : ∀ X ∈ ordered k c, ∀ e ∈ X, e ∈ S) :
    total S (marginal k c) = (ordered k c).length * (3*k) :=
  total_freq nd sup (fun _ hX => (ordered_properties hc hX).2)

theorem marginal_pos (hc : c=0 ∨ c=1) (hX : X ∈ ordered k c) (he : e ∈ X) :
    0 < marginal k c e := by
  have h := term_le hX (fun Y => hits Y e)
  rw [hits_eq (ordered_properties hc hX).1 he] at h
  exact h

theorem marginal_le (hc : c=0 ∨ c=1) (k : Nat) (e : AugEdge) :
    marginal k c e ≤ (ordered k c).length := by
  refine Nat.le_trans ?_ (show total (ordered k c) (fun _ => 1) ≤ (ordered k c).length by simp [total_const])
  unfold marginal frequency
  apply total_le
  intro Y hY
  rcases hits_le (ordered_properties hc hY).1 e with h|h <;> omega

end QueensPadding

import DummyEnergy

/-! Fractional matching induced by the uniform ordered histories.
Real edge weights have exact primary loads, bounded label loads, and
total k times the common denominator N. Even order has no edge on
label n. -/

namespace QueensUpper
open QueensGeometry QueensOrient QueensPadding QueensChain QueensMass

def primaryLoad (k : Nat) (c i : Int) :=
  total (edges k) (fun p => if Primary p i then marginal k c (.inl p) else 0)

structure Profile (k : Nat) (c : Int) : Prop where
  primary : ∀ i ∈ indices k, primaryLoad k c i = (ordered k c).length
  label : ∀ d ∈ indices (2*k), realLoad k c d ≤ (ordered k c).length
  labelEnd : realLoad k c (order k c) = 0
  totalReal : total (edges k) (fun p => marginal k c (.inl p)) = (ordered k c).length*k

variable {k : Nat} {c i d : Int}

theorem primary_total (hc : c=0 ∨ c=1) (hi : i ∈ indices k) :
    primaryLoad k c i = (ordered k c).length := by
  have eq := marginal_linear hc k (fun e => hits (primaries e) i)
  rw [pool,total_append,total_map,total_map] at eq
  unfold hits at eq
  have Xone : ∀ X ∈ ordered k c, total X
      (fun e => total (primaries e) (fun a => indicator a i)) = 1 := by
    intro X hX
    rw [← total_flatMap]
    have p := (ordered_perfect hc hX).prim
    exact unique_hit (p.symm.nodup (nd_indices _)) (p.mem_iff.mpr hi)
  rw [total_congr Xone,total_const,Nat.mul_one] at eq
  simp only [primaries,total_nil,Nat.mul_zero,total_const,Nat.add_zero] at eq
  rw [← eq]
  apply total_congr
  intro p hp
  have hv := (mem_edges.mp hp).1
  unfold Valid at hv
  simp only [Primary, total_cons, total_nil, indicator]
  split <;> split <;> split <;> simp <;> omega

theorem real_load_le (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) :
    realLoad k c d ≤ (ordered k c).length := by
  have := label_split hc hd
  omega

theorem real_load_end (hc : c=0 ∨ c=1) (k : Nat) :
    realLoad k c (order k c) = 0 := by
  have zero : ∀ p ∈ edges k,
      (if Label c p (order k c) then marginal k c (.inl p) else 0) = 0 := by
    intro p hp
    have h := mem_edges.mp hp
    apply if_neg
    unfold Valid at h
    unfold Label order
    omega
  rw [realLoad,total_congr zero,total_const,Nat.mul_zero]

theorem total_real (hc : c=0 ∨ c=1) (k : Nat) :
    total (edges k) (fun p => marginal k c (.inl p)) = (ordered k c).length*k := by
  have h := total_marginal hc (nd_pool k) (pool_sup hc)
  rw [pool,total_append,total_map,total_map,aux_total hc k] at h
  rw [show 3*k=k+2*k by omega, Nat.mul_add] at h
  exact Nat.add_right_cancel h

theorem marginal_profile (hc : c=0 ∨ c=1) (k : Nat) : Profile k c :=
  ⟨fun _ hi => primary_total hc hi,fun _ hd => real_load_le hc hd,
    real_load_end hc k, total_real hc k⟩

#print axioms marginal_profile
end QueensUpper

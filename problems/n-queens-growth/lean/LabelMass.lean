import CandidatePool

/-! Summing edge marginal counts against a test function gives the
sum of the test functions over all histories. Taking the test function
to be incidence with a label proves exact conservation at that label. -/
namespace QueensPadding
open QueensChain QueensAMGM QueensMass QueensOrient QueensGeometry

variable {α β : Type} {k : Nat} {c d : Int}

theorem total_congr {X : List α} {f g : α → Nat} (h : ∀ x ∈ X, f x = g x) :
    total X f = total X g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_map (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  simp only [total,List.map_map,Function.comp_def]

theorem weighted_single [DecidableEq α] {xs : List α} {e : α} (nd : xs.Nodup)
    (he : e ∈ xs) (f : α → Nat) :
    total xs (fun x => indicator e x * f x) = f e := by
  calc
    _ = total xs (fun x => indicator x e * f e) := by
      apply total_congr
      intro x _
      by_cases h : x = e
      · rw [h]
      · simp [indicator,h,Ne.symm h]
    _ = _ := by rw [total_mul,unique_hit nd he,Nat.one_mul]

theorem marginal_linear (hc : c=0 ∨ c=1) (k : Nat) (f : AugEdge → Nat) :
    total (pool k) (fun e => marginal k c e * f e) =
      total (ordered k c) (fun X => total X f) := by
  unfold marginal frequency
  simp only [← total_mul]
  rw [interchange]
  apply total_congr
  intro X hX
  unfold hits
  simp only [← total_mul]
  rw [interchange]
  exact total_congr (fun e he => weighted_single (nd_pool k) (pool_sup hc X hX e he) f)

theorem label_total (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) :
    total (pool k) (fun e => marginal k c e * hits (labels c e) d) = (ordered k c).length := by
  rw [marginal_linear hc]
  have eq : ∀ X ∈ ordered k c, total X (fun e => hits (labels c e) d) = 1 := by
    intro X hX
    unfold hits
    rw [← total_flatMap]
    have p := (ordered_perfect hc hX).diag
    exact unique_hit (p.symm.nodup (nd_indices _)) (p.mem_iff.mpr hd)
  rw [total_congr eq, total_const,Nat.mul_one]

def realLoad (k : Nat) (c d : Int) :=
  total (edges k) (fun p => if Label c p d then marginal k c (.inl p) else 0)

theorem label_split (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) :
    total (indices k) (fun a => marginal k c (.inr (a,d))) + realLoad k c d =
      (ordered k c).length := by
  rw [← label_total hc hd, pool]
  have add (X Y : List AugEdge) (f : AugEdge → Nat) :
      total (X++Y) f = total X f + total Y f := by
    rw [total,List.map_append,sum_append]
    rfl
  rw [add, total_map,total_map,auxPool,total_flatMap,Nat.add_comm]
  congr 1
  · unfold realLoad
    apply total_congr
    intro p hp
    by_cases h : Label c p d
    · rw [if_pos h]
      have nd : (two c p).Nodup := by
        have hv := (mem_edges.mp hp).1
        unfold Valid at hv
        simp [two]
        omega
      rw [labels,hits_eq nd (mem_two.mpr h),Nat.mul_one]
    · rw [if_neg h, labels,no_hit (fun hv => h (mem_two.mp hv)),Nat.mul_zero]
  · apply total_congr
    intro a _
    rw [total_map]
    refine Eq.trans (weighted_single (nd_indices _) hd (fun x => marginal k c (.inr (a,x)))).symm ?_
    apply total_congr
    intro x _
    rw [indicator_symm d x, Nat.mul_comm]
    simp [hits,labels]

#print axioms label_split
end QueensPadding

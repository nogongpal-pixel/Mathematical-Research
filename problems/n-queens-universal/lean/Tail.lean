import Conditions

namespace Queens

/-- Take one point from each consecutive block of length 2h+1.
The second index doubles the first modulo 2h+1. -/
private def tailEdge (b h i : Nat) : Edge :=
  (2*b + i + 1, 2*b + (2*h+1) + (if i ≤ h then 2*i else 2*i-(2*h+1)) + 1)

/-- The two halves have disjoint difference ranges. A collision between
their sums would make the block size a multiple of three. -/
private theorem tail_compatible {b h i j : Nat} (high : h ≤ 4*b)
    (mod3 : (2*h+1)%3 ≠ 0) (lt : i < j) (top : j < 2*h+1) :
    Compatible (tailEdge b h i) (tailEdge b h j) := by
  simp only [Compatible, tailEdge]
  (repeat' split) <;> omega

/-- Add a fresh matching above 2b. The smallest difference is h+1,
and the largest sum is at most 4b+3(2h+1). -/
theorem tail_spec (b h : Nat) (low : b ≤ h) (high : h ≤ 4*b)
    (mod3 : (2*h+1)%3 ≠ 0) :
    ∃ ts : List Edge, ts.length = 2*h+1 ∧
      (∀ p ∈ ts, Valid (b+(2*h+1)) p ∧ 2*b < p.1 ∧ h < p.2-p.1 ∧
        p.1+p.2 ≤ 4*b+3*(2*h+1)) ∧ ts.Pairwise Compatible := by
  -- Only the upper bound on h is needed for the appended pairs themselves.
  have _ := low
  refine ⟨(List.range (2*h+1)).map (tailEdge b h), ?_, ?_, ?_⟩
  · simp
  · simp only [List.forall_mem_map, List.mem_range, Valid, tailEdge]
    intro j hj
    split <;> omega
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem
      (fun _ hj lt => tail_compatible high mod3 lt (List.mem_range.mp hj)))

#print axioms tail_spec
end Queens

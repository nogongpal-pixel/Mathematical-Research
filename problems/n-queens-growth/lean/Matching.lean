import Seeds
namespace Queens

/-- For every k ≥ 4 there is a perfect pairing whose positive
    differences avoid both the sums and the sums minus one. -/
theorem universal_matching (k : Nat) (hk : 4 ≤ k) : Realized k (cap k) :=
  allOrders tail_spec base_cases k hk

#print axioms universal_matching

end Queens

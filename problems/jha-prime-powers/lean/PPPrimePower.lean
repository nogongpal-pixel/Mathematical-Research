import PPOrderSum
import TowerVal
import PPCenterUnit

namespace Four.Tower.PrimePower
open Four.Tower Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

private theorem odd_length (h5 : 5 < p) (r : ℕ) : 2*(p^r / 2)+1 = p^r := by
  have := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
  omega

theorem row_leading (j : Kind) (h5 : 5 < p) (r : ℕ) (u : R p)
    (hc : ∃ e : R p, Reduced p (entry j (p^r/2) (p^r/2) / (p:ℚ)^(2*r)) (u+(p:R p)*e)) :
    ∃ e : R p, Reduced p ((∑ i ∈ range (p^r), entry j (p^r/2) i)/(p:ℚ)^(2*r))
      (u+(p:R p)*e) := by
  have hn := odd_length h5 r
  obtain ⟨d,hd⟩ := hc
  obtain ⟨e,he⟩ := leading_digit (entry j (p^r/2)) (p^r) (p^r/2) (by omega) _
    (entry_ne _ _ _ (by omega)) hd (fun i hi hne => ⟨entry_ne _ _ _ (by omega),
     Orders.entry_off_order _ h5 hn (by omega) hne⟩)
  exact ⟨d+e, by convert he using 1; ring⟩

/-- For every exponent r the normalized VII sum has leading residue 1 mod p. -/
theorem seven_leading (h5 : 5 < p) (r : ℕ) :
    ∃ e : R p, Reduced p (normalized p r t7) (1+(p:R p)*e) := by
  have hc := Centre.center7_unit h5 r
  have hn := odd_length h5 r
  have h := row_leading .VII h5 r 1 (by simpa only [entry,rightSide,hn] using hc)
  simpa only [normalized,(finite_rows (p^r)).1,positive,entry,rightSide,hn] using h

/-- The rational truncation is nonzero and has exact valuation 2r. -/
theorem seven_exact_order (h5 : 5 < p) (r : ℕ) :
    total t7 (p^r) ≠ 0 ∧ padicValRat p (total t7 (p^r)) = 2*r :=
  order_unnormalize (a:=1) hp.out.not_dvd_one (by simpa using seven_leading h5 r)

end Four.Tower.PrimePower

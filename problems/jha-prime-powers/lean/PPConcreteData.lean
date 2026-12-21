import PPCenterMoreUnit
import PPShort
import PPNegAlign
import PPPosAlign
import PPFactorScale

/-! The canonical factorial rows, with the local transfer hypotheses made explicit. -/
namespace Four.Tower.PrimePower
open Centered
variable {p : ℕ} [hp : Fact p.Prime]

/-- All three rows represent the original rational sums at every level. -/
theorem factorial_represents (j : Kind) (h5 : 5<p) :
    Represents (factorialRow j) (canonicalRow p j) := by
  apply canonical_represents j h5
  intro r _
  have hn : 2*(p^r/2)+1 = p^r := canonical_length h5 r
  cases j with
  | VII =>
    obtain ⟨e,he⟩ := Centre.center7_unit h5 r
    exact ⟨_,by simpa only [entry,rightSide,hn,half] using he⟩
  | IX =>
    obtain ⟨e,he⟩ := Centre.center9_unit h5 r
    exact ⟨_,by simpa only [entry,rightSide,hn,half] using he⟩
  | VIII =>
    obtain ⟨e,he⟩ := Centre.center8_unit h5 r
    have hpos : p^r-1-(p^r/2) = p^r/2 := by omega
    exact ⟨_,by simpa only [entry,leftSide,hn,hpos,half] using he⟩

/-- Alignment of every positive term at a multiple of the prime, modulo p³. -/
theorem canonical_pos_align (j : Kind) (h5 : 5 < p) (r k : ℕ)
    (hk : 0 < k) (hle : k ≤ half p (r+1)) :
    ∃ e : R p, (canonicalRow p j).pos (r+2) (p*k) * c p^(2*k) =
      (canonicalRow p j).pos (r+1) k * (1+(p:R p)^3*e) :=
  pos_align_of_short_scale j h5 r k hk hle (positive_factors_scale h5 j r k hk hle)

/-- The remaining input to the canonical local recurrence is the change of scale of the center. -/
theorem canonical_product_data (j : Kind) (h5 : 5 < p)
    (center : ∀ r, (canonicalRow p j).center (r+2) * c p ^ (p*(Short.paramA j*p^r)) =
      (canonicalRow p j).center (r+1)) :
    ProductData (Short.paramA j) (canonicalRow p j) where
  origin _ := canonical_origin _ _
  pos_order _ _ hs ht := (canonical_orders _ h5 hs ht).1
  neg_order _ _ hs ht := (canonical_orders _ h5 hs ht).2
  scale := center
  pos_align := canonical_pos_align j h5
  neg_align := canonical_neg_align j h5
  products := Short.canonical_products h5 j

end Four.Tower.PrimePower

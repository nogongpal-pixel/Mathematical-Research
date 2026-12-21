import PPPfaffCenter
import PPPfaffMoments

namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem positive_from_evaluated (h5 : 5<p) {z : R p}
    (eval : let m := half p 1
            let h := height m
            Reduced p ((E (-(3*h)) m * E (-(2*h)) m / E h m +
              E (-(4*h)) m / E (2*h) m)/2) z) :
    Reduced p ((pNum false (Centre.Q p) / pDen false (Centre.Q p) +
        pNum true (Centre.Q p) / pDen true (Centre.Q p))/2) ((canonicalRow p .VII).center 1 * z) := by
  have hn := canonical_length (p:=p) h5 1
  have hq := congrArg (fun n : ℕ => (n:ℚ)) hn
  change ((2*half p 1+1:ℕ):ℚ)=((p^1:ℕ):ℚ) at hq
  push_cast at hq
  have hh : height (half p 1) = (p:ℚ)/2 := by unfold height; linear_combination hq/2
  have hm : half p 1 = p/2 := by simp [half]
  dsimp only at eval
  rw [hh,hm] at eval
  have qr (i : ℤ) (t : ℚ) (ht : (i:ℚ)*(p:ℚ)/4=t) : E t (p/2)=Centre.Q p i := by rw [Centre.Q,ht]
  rw [qr (-6) _ (by push_cast; ring),qr (-4) _ (by push_cast;ring),
      qr 2 _ (by push_cast;ring),qr (-8) _ (by push_cast;ring),qr 4 _ (by push_cast;ring)] at eval
  have hr : Reduced p (centerQ p 1 .VII) ((canonicalRow p .VII).center 1) := by
    apply reduce_nonneg
    obtain ⟨e,he⟩ := center7_unit h5 1
    unfold half at hn
    apply reduced_nonnegative (u:=1+(p:R p)*e)
    simpa only [centerQ,entry,rightSide,hn,half] using he
  convert reduced_mul hr eval using 1
  change _ = centerQ p 1 .VII * _
  rw [← show centerQ p 1 .VII * (Centre.Q p (-6)*Centre.Q p (-4)/Centre.Q p 2) =
    pNum false (Centre.Q p)/pDen false (Centre.Q p) from pfaff_center_first h5,
    ← show centerQ p 1 .VII * (Centre.Q p (-8)/Centre.Q p 4) =
    pNum true (Centre.Q p)/pDen true (Centre.Q p) from pfaff_center_second h5]
  ring
end Four.Tower.PrimePower.Pfaff

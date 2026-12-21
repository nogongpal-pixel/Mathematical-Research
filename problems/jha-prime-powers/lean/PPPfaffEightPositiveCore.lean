import PPPfaffEightCenter

namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem positive_eight_from_evaluated (h5 : 5<p) {z : R p}
    (eval : let m := half p 1
            let h := height m
            Reduced p ((3*(E (-(4*h)) m * E (-(5*h)) m /(E (-h) m*E (-(2*h)) m)) -
              E (-(6*h)) m)/2) z) :
    Reduced p ((3*(q8Num true (Centre.Q p)/q8Den true (Centre.Q p)) -
        q8Num false (Centre.Q p)/q8Den false (Centre.Q p))/2) (4*(canonicalRow p .VIII).center 1 * z) := by
  have hn := canonical_length (p:=p) h5 1
  have hq := congrArg (fun n : ℕ => (n:ℚ)) hn
  change ((2*half p 1+1:ℕ):ℚ)=((p^1:ℕ):ℚ) at hq
  push_cast at hq
  have hh : height (half p 1) = (p:ℚ)/2 := by unfold height; linear_combination hq/2
  have hm : half p 1 = p/2 := by simp [half]
  dsimp only at eval
  rw [hh,hm] at eval
  have qr (i : ℤ) (t : ℚ) (ht : (i:ℚ)*(p:ℚ)/4=t) : E t (p/2)=Centre.Q p i := by rw [Centre.Q,ht]
  rw [qr (-8) _ (by push_cast;ring),qr (-10) _ (by push_cast;ring),qr (-2) _ (by push_cast;ring),
      qr (-4) _ (by push_cast;ring),qr (-12) _ (by push_cast;ring)] at eval
  have hr : Reduced p (centerQ p 1 .VIII) ((canonicalRow p .VIII).center 1) := by
    apply reduce_nonneg
    obtain ⟨e,he⟩ := center8_unit h5 1
    have hv : p^1-1-half p 1 = half p 1 := by omega
    unfold half at hn hv
    apply reduced_nonnegative (u:=(4:R p)⁻¹+(p:R p)*e)
    simpa only [centerQ,entry,leftSide,hn,hv,half] using he
  have h4 : Reduced p (4:ℚ) (4:R p) := by simpa using Short.red_nat (p:=p) 4
  convert reduced_mul (reduced_mul h4 hr) eval using 1
  linear_combination (norm := ring_nf) pfaff_eight_center_first h5/2 - 3*pfaff_eight_center_second h5/2
end Four.Tower.PrimePower.Pfaff

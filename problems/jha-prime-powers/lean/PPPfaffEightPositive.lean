import PPPfaffEightPositiveCore
import PPBalanceEightEval
import PPPfaff
import TowerHarmonic
namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

theorem positive_eight_from_average (h5 : 5<p) {z : R p}
    (avg : let m := half p 1
           Reduced p ((∑ s ∈ range (p/2+1),
             (-Balance.F8 m s 0+3*Balance.F8 m s (-height m)))/2) z) :
    Reduced p ((3*(q8Num true (Centre.Q p)/q8Den true (Centre.Q p)) -
        q8Num false (Centre.Q p)/q8Den false (Centre.Q p))/2) (4*(canonicalRow p .VIII).center 1*z) := by
  apply positive_eight_from_evaluated h5
  have v := Balance.eight_closed_eval Four.PrimePfaff.pfaff (half p 1)
  dsimp only at avg v ⊢
  have hm : p/2=half p 1 := by simp [half]
  rw [hm,v] at avg
  exact avg

theorem eight_center_cubic (h5 : 5<p) (z : R p) :
    4*(canonicalRow p .VIII).center 1*((p:R p)^3*z)=(p:R p)^3*z := by
  obtain ⟨e,he⟩ := center8_unit h5 1
  have hn := canonical_length (p:=p) h5 1
  have hv : p^1-1-half p 1=half p 1 := by omega
  unfold half at hn hv
  have hr : Reduced p (centerQ p 1 .VIII) ((4:R p)⁻¹ + (p:R p)*e) := by
    simpa only [centerQ,entry,leftSide,hn,hv,half] using he
  have eq := (reduce_nonneg (reduced_nonnegative hr)).unique hp.out hr
  change (canonicalRow p .VIII).center 1 = _ at eq
  have u : IsUnit (4:R p) := by simpa using Harmonic.cast_unit hp.out 4 (by omega) (by omega)
  have h4 : (p:R p)^4=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rw [eq]
  linear_combination (norm:=ring_nf) (p:R p)^3*z*ZMod.mul_inv_of_unit _ u + 4*e*z*h4

end Four.Tower.PrimePower.Pfaff

import PPCenterSiblingCube
import PPSevenComplete
import PPSignedBranches
import PPPfaffNinePositive
import PPPfaffEightPositive

namespace Four.Tower.PrimePower
open Finset Centered Pfaff
open private unit6 from PPSevenAssembly
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private theorem cancel_unit {k x : R p} (hk : IsUnit k) (h : k*x=0) : x=0 := by
  have e := congrArg (fun t : R p => k⁻¹*t) h
  simpa only [←mul_assoc,ZMod.inv_mul_of_unit _ hk,one_mul,mul_zero] using e

theorem initial_row7 (h5 : 5<p) : rowDigit p 1 .VII=1-correction p := by
  apply seven_of_blocks h5 (positive_product_bernoulli h5)
  rw [mul_assoc,center_neg_first h5]
  simpa only [negSign,Int.cast_one,mul_one] using negative_bernoulli_of_moment .VII h5 (inverse_moment_bernoulli h5)

theorem initial_row9 (h5 : 5<p) : rowDigit p 1 .IX=3+3*correction p := by
  let C := (canonicalRow p .IX).center 1
  let N := ∑ i ∈ range (p/2+1), (canonicalRow p .IX).neg 1 i
  let P := ∑ i ∈ range (p/2+1), (canonicalRow p .IX).pos 1 i
  let B := rationalResidue p (_root_.bernoulli (p-3))
  have pos : 4*(C*P)=12-7*(p:R p)^3*B := nine_branch_bernoulli h5 (positive_nine_reduced h5)
  have neg : 4*N=7*(p:R p)^3*B := by
    simpa [negSign,N,B] using negative_bernoulli_of_moment .IX h5 (inverse_moment_bernoulli h5)
  obtain ⟨e,he⟩ := Centre.center9_base_modcube h5
  obtain ⟨d,hd⟩ := negative_bulk_first .IX h5
  change N=(p:R p)^3*d at hd
  have hc : C*N=3*N := by
    rw [hd]
    dsimp only [C]
    rw [he]
    unfold Centre.exp2
    linear_combination (norm:=ring_nf) d*(-15*logApprox p+3*(p:R p)*((-5)*logApprox p)^2*2⁻¹+
      (p:R p)^2*e)*p_four_zero p
  have eq : 4*(rowDigit p 1 .IX-(3+3*correction p))=0 := by
    simp only [rowDigit, Row.value, half,pow_one,sum_add_distrib,correction]
    change 4*(C*(P+N)-(3+3*(7*(6:R p)⁻¹*(p:R p)^3*B)))=0
    linear_combination (norm:=ring_nf) pos+3*neg+4*hc-
      14*(p:R p)^3*B*ZMod.mul_inv_of_unit _ (unit6 h5)
  exact sub_eq_zero.mp (cancel_unit (by simpa using Harmonic.cast_unit hp.out 4 (by omega) (by omega)) eq)

theorem nine_bernoulli (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r) :
    Congruent p (2*r+4) (total t9 (p^r)) ((p:ℚ)^(2*r)*(3+3*bernoulliTerm p)) := by
  have a := three_residues h5 hr .IX
  rw [same_level h5 hr,initial_row9 h5] at a
  have b := Reduced.add hp.out (Short.red_nat (p:=p) 3) (reduced_mul (Short.red_nat 3) (correction_reduced h5))
  apply normalized_four a
  simpa using b

end Four.Tower.PrimePower

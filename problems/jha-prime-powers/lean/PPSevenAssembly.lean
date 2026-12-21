import PPPfaffBernoulli
import PPTransfer
import PPBaseCombine

namespace Four.Tower.PrimePower.Pfaff
open Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

private theorem unit6 (h5 : 5 < p) : IsUnit (6:R p) := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  simpa using Harmonic.cast_unit hp.out 6 (by omega) (by omega)

theorem seven_of_blocks (h5 : 5 < p)
    (pos : 12*(canonicalRow p .VII).center 1*
      (∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s) =
      12+7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)))
    (neg : 4*(canonicalRow p .VII).center 1*
      (∑ s ∈ range (p/2+1), (canonicalRow p .VII).neg 1 s) =
      -7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3))) :
    rowDigit p 1 .VII=1-correction p := by
  have u2 := Harmonic.cast_unit hp.out 2 (by omega) (by omega)
  have u12 : IsUnit (12:R p) := by convert (unit6 h5).mul u2 using 1; norm_num
  have eq : 12*(rowDigit p 1 .VII-(1-correction p))=0 := by
    simp only [rowDigit,Row.value,half,pow_one,sum_add_distrib,correction]
    linear_combination pos+3*neg +
      14*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3))*ZMod.mul_inv_of_unit _ (unit6 h5)
  have he := congrArg (fun z : R p => (12:R p)⁻¹*z) eq
  dsimp only at he
  rw [←mul_assoc,ZMod.inv_mul_of_unit _ u12,one_mul,mul_zero] at he
  exact sub_eq_zero.mp he

theorem center_neg_first (h5 : 5 < p) :
    (canonicalRow p .VII).center 1*(∑ s ∈ range (p/2+1), (canonicalRow p .VII).neg 1 s)=
      ∑ s ∈ range (p/2+1), (canonicalRow p .VII).neg 1 s := by
  obtain ⟨a,ha⟩ := center7_base_modsq h5
  obtain ⟨b,hb⟩ := negative_bulk_first .VII h5
  rw [ha,hb]
  linear_combination (norm:=ring_nf) ((p:R p)*a-3*logApprox p)*b*p_four_zero p

theorem seven_from_residue (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r)
    (base : rowDigit p 1 .VII=1-correction p) :
    Congruent p (2*r+4) (total t7 (p^r)) ((p:ℚ)^(2*r)*(1-bernoulliTerm p)) := by
  have red := three_residues h5 hr .VII
  rw [same_level h5 hr,base] at red
  have neg := reduced_mul (Short.red_int (p:=p) (-1)) (correction_reduced h5)
  have rhs := Reduced.add hp.out (redOne (p:=p)) neg
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg] at rhs
  exact normalized_four red rhs

end Four.Tower.PrimePower.Pfaff

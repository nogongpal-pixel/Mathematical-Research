import PPPfaffMoments
import PPGlaisher

namespace Four.Tower.PrimePower.Pfaff
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem unitFour (h5 : 5 < p) : IsUnit (4:R p) := by
  have hu := Four.Tower.Harmonic.cast_unit hp.out 4 (by omega) (by omega)
  simpa using hu

theorem power_moment (h5 : 5 < p) (k n : ℕ) :
    (4:R p)^k*(∑ i ∈ range n,slot p i^k)=harmMoment p k n := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change (4:R p)^k*(4⁻¹*((i+1:ℕ):R p)⁻¹)^k=(((i+1:ℕ):R p)⁻¹)^k
  rw [←mul_pow,←mul_assoc,ZMod.mul_inv_of_unit _ (unitFour h5),one_mul]

def branch (p : ℕ) (b : Bool) : R p :=
  1-11*(p:R p)^2*(∑ i ∈ range (p/2),slot p i^2) -
    (cubic b:R p)*(p:R p)^3*(∑ i ∈ range (p/2),slot p i^3)

/-- Glaisher's inverse-square and inverse-cube congruences evaluate the
mean of the two Pfaff product contributions. -/
theorem mean_bernoulli (h5 : 5 < p) :
    6*(branch p false+branch p true) = 12+7*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  let B := rationalResidue p (_root_.bernoulli (p-3))
  obtain ⟨u,hu⟩ := (square_bernoulli h5).1
  obtain ⟨v,hv⟩ := cubered h5
  have hA := power_moment h5 2 (p/2)
  have hC := power_moment h5 3 (p/2)
  have h : 16*(6*(branch p false+branch p true)-12-7*(p:R p)^3*B)=0 := by
    dsimp [branch,cubic,B]
    linear_combination (norm:=ring_nf) -132*(p:R p)^2*hA-210*(p:R p)^3*hC-
      44*(p:R p)^2*hu-210*(p:R p)^3*hv-(44*u+210*v)*p_four_zero p
  have u16 : IsUnit (16:R p) := by convert (unitFour h5).pow 2 using 1; norm_num
  have hh := congrArg (fun z : R p => (16:R p)⁻¹*z) h
  dsimp only at hh
  rw [←mul_assoc,ZMod.inv_mul_of_unit _ u16,one_mul,mul_zero] at hh
  change 6*(branch p false+branch p true)=12+7*(p:R p)^3*B
  linear_combination hh

end Four.Tower.PrimePower.Pfaff

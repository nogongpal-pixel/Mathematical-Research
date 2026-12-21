import PPFinalAssembly

namespace Four.Tower.PrimePower
open Finset Centered Pfaff
open private unit6 from PPSevenAssembly
open private cancel_unit from PPFinalAssembly
variable {p : ℕ} [hp : Fact p.Prime]

theorem initial_row8_from_positive (h5 : 5 < p)
    (true_pos : 48*(canonicalRow p .VIII).center 1 *
      (∑ s ∈ range (p/2+1), (canonicalRow p .VIII).pos 1 s) =
      12-161*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3))) :
    rowDigit p 1 .VIII=13-correction p := by
  let C := (canonicalRow p .VIII).center 1
  let P := ∑ s ∈ range (p/2+1), (canonicalRow p .VIII).pos 1 s
  let N := ∑ s ∈ range (p/2+1), (canonicalRow p .VIII).neg 1 s
  let B := rationalResidue p (_root_.bernoulli (p-3))
  change 48*C*P=12-161*(p:R p)^3*B at true_pos
  obtain ⟨d,hd⟩ := negative_bulk_first .VIII h5
  change N=(p:R p)^3*d at hd
  have cn : 4*C*N=N := by rw [hd]; exact eight_center_cubic h5 d
  have neg : 4*N= -7*(p:R p)^3*B := by
    simpa only [negSign,Int.cast_one,mul_one] using negative_bernoulli_of_moment .VIII h5 (inverse_moment_bernoulli h5)
  have eq : 12*(4*(canonicalRow p .VIII).value 1-(1-13*correction p))=0 := by
    simp only [Row.value,half,pow_one,sum_add_distrib,correction]
    change 12*(4*(C*(P+N))-(1-13*(7*(6:R p)⁻¹*(p:R p)^3*B)))=0
    linear_combination (norm:=ring_nf) true_pos+3*neg+12*cn+
      182*(p:R p)^3*B*ZMod.mul_inv_of_unit _ (unit6 h5)
  have hu2 : IsUnit (2:R p) := by simpa using Harmonic.cast_unit hp.out 2 (by omega) (by omega)
  have hu12 : IsUnit (12:R p) := by convert (unit6 h5).mul hu2 using 1; norm_num
  have r8 := sub_eq_zero.mp (cancel_unit hu12 eq)
  have r9 : (canonicalRow p .IX).value 1=3+3*correction p := initial_row9 h5
  rw [rowDigit]
  linear_combination 4*r9+r8

theorem full_of_initial_eight (h5 : 5 < p) {r : ℕ} (hr : 1 ≤ r)
    (base : rowDigit p 1 .VIII=13-correction p) : Conclusion p r (correction p) := by
  have h (j : Kind) := three_residues h5 hr j
  simp only [same_level h5 hr] at h
  refine ⟨?_,?_,?_⟩
  · simpa only [summand,initial_row7 h5] using h .VII
  · simpa only [summand,base] using h .VIII
  · simpa only [summand,initial_row9 h5] using h .IX

end Four.Tower.PrimePower

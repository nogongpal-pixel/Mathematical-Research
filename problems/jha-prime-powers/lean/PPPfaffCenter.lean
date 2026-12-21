import PPQuarter
import PPHalfSplit
import PPCenterScale
import PPCenterCube

namespace Four.Tower.Centre
open Finset PrimePower Centered
variable {p : ℕ} [hp:Fact p.Prime]

private theorem center_q (h5 : 5 < p) :
    centerQ p 1 .VII =
      Q p (-2)^4 * Q p 2^3 * Q p 1 * Q p (-3) / Q p (-4)^4 := by
  let ho := hp.out.odd_of_ne_two (by omega)
  have fone := E_prime_halves ho 1
  have fhalf := E_prime_halves ho (1/2)
  have pow := E_prime_power ho
  have e : E (p:ℚ) (p-1) = Q p 2 * Q p (-4) / Q p (-2) := by
    unfold Q
    norm_num at fone ⊢
    convert fone using 1 <;> ring_nf
  have f : E ((p:ℚ)/2) (p-1) = Q p 1 * Q p (-3) / Q p (-2) := by
    unfold Q
    norm_num at fhalf ⊢
    convert fhalf using 1 <;> ring_nf
  have c : (4:ℚ)^(p-1) = (Q p (-4)/Q p (-2))^2 := by
    unfold Q
    norm_num at pow ⊢
    convert pow using 1 <;> ring_nf
  have neg : E (-(p:ℚ)) (p/2) = Q p (-4) := by
    unfold Q; push_cast; congr 1; ring
  unfold centerQ
  rw [center_formula7 h5]; simp only [pow_one,half]
  rw [e,f,neg,reciprocal_pow_comm, c]
  field_simp [Q_ne h5]

theorem pfaff_center_first (h5 : 5<p) :
    centerQ p 1 .VII * (Q p (-6)*Q p (-4)/Q p 2) =
      Q p (-2)^4 * Q p 2^2 * Q p 1 * Q p (-3) * Q p (-6) / Q p (-4)^3 := by
  rw [center_q h5]
  field_simp [Q_ne h5]

theorem pfaff_center_second (h5 : 5<p) :
    centerQ p 1 .VII * (Q p (-8)/Q p 4) =
      Q p (-2)^4 * Q p 2^3 * Q p 1 * Q p (-3) * Q p (-8) / (Q p 4 * Q p (-4)^4) := by
  rw [center_q h5]
  ring
end Four.Tower.Centre

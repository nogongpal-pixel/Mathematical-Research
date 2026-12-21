import PPPfaffCenter
namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

def q8Num {K : Type*} [CommRing K] (b : Bool) (f : ℤ → K) : K :=
  if b then f (-2)^11*f 1*f 2^3*f (-3)*f (-8)*f (-10)
  else f (-2)^12*f 1*f 2^3*f (-3)*f (-12)

def q8Den {K : Type*} [CommRing K] (b : Bool) (f : ℤ → K) : K :=
  if b then f (-4)^11*f 4^2 else f (-4)^10*f 4^2

private theorem center8_q (h5 : 5 < p) :
    4 * centerQ p 1 .VIII =
      Centre.Q p (-2)^12 * Centre.Q p 1 * Centre.Q p 2^3 * Centre.Q p (-3) /
        (Centre.Q p (-4)^10 * Centre.Q p 4^2) := by
  have ho := hp.out.odd_of_ne_two (by omega)
  have fone := E_prime_halves ho 1
  have fhalf := E_prime_halves ho (1/2)
  have pow := E_prime_power ho
  have e : E (p:ℚ) (p-1) = Centre.Q p 2 * Centre.Q p (-4) / Centre.Q p (-2) := by
    unfold Centre.Q
    norm_num at fone ⊢
    convert fone using 1 <;> ring_nf
  have f : E ((p:ℚ)/2) (p-1) = Centre.Q p 1 * Centre.Q p (-3) / Centre.Q p (-2) := by
    unfold Centre.Q
    norm_num at fhalf ⊢
    convert fhalf using 1 <;> ring_nf
  have qpos : E (p:ℚ) (p/2) = Centre.Q p 4 := by unfold Centre.Q; push_cast; congr 1; ring
  have qneg : E (-(p:ℚ)) (p/2) = Centre.Q p (-4) := by unfold Centre.Q; push_cast; congr 1; ring
  have c : (4:ℚ)^(p-1) = (Centre.Q p (-4)/Centre.Q p (-2))^2 := by
    unfold Centre.Q
    norm_num at pow ⊢
    convert pow using 1 <;> ring_nf
  unfold centerQ
  rw [center_formula8 h5]; simp only [pow_one,half]
  rw [e,f,qpos,qneg,reciprocal_pow_comm,c]
  field_simp [Q_ne h5] <;> ring

theorem pfaff_eight_center_first (h5 : 5<p) :
    (4*centerQ p 1 .VIII) * Centre.Q p (-12) =
      q8Num false (Centre.Q p)/q8Den false (Centre.Q p) := by
  rw [center8_q h5]
  simp only [q8Num,q8Den,Bool.false_eq_true,if_false]
  ring

theorem pfaff_eight_center_second (h5 : 5<p) :
    (4*centerQ p 1 .VIII) * (Centre.Q p (-8)*Centre.Q p (-10)/(Centre.Q p (-2)*Centre.Q p (-4))) =
      q8Num true (Centre.Q p)/q8Den true (Centre.Q p) := by
  rw [center8_q h5]
  simp only [q8Num,q8Den,if_true]
  field_simp [Q_ne h5]

end Four.Tower.PrimePower.Pfaff

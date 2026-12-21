import PPPfaffCenter
namespace Four.Tower.PrimePower.Pfaff
open Finset Centre Centered
variable {p : ℕ} [hp : Fact p.Prime]

def q9Num {K : Type*} [CommRing K] (b : Bool) (f : ℤ → K) : K :=
  if b then f (-2)^5*f 2^2*f 1*f (-3)*f 3*f (-5)*f (-8)*f (-6)
  else f (-2)^5*f 2^3*f 1*f (-3)*f 3*f (-5)*f (-10)

def q9Den {K : Type*} [CommRing K] (b : Bool) (f : ℤ → K) : K :=
  if b then f (-4)^7*f 4 else f (-4)^6*f 6

private theorem center9_q (h5 : 5 < p) :
    centerQ p 1 .IX =
      3 * Centre.Q p (-2)^5 * Centre.Q p 2^3 * Centre.Q p 1 * Centre.Q p (-3) *
        Centre.Q p 3 * Centre.Q p (-5) / Centre.Q p (-4)^7 := by
  have ho := hp.out.odd_of_ne_two (by omega)
  have fone := E_prime_halves ho 1
  have fhalf := E_prime_halves ho (1/2)
  have fthree := E_prime_halves ho (3/2)
  have pow := E_prime_power ho
  have e : E (p:ℚ) (p-1) = Centre.Q p 2 * Centre.Q p (-4) / Centre.Q p (-2) := by
    unfold Centre.Q
    norm_num at fone ⊢
    convert fone using 1 <;> ring_nf
  have f : E ((p:ℚ)/2) (p-1) = Centre.Q p 1 * Centre.Q p (-3) / Centre.Q p (-2) := by
    unfold Centre.Q
    norm_num at fhalf ⊢
    convert fhalf using 1 <;> ring_nf
  have g : E (3*(p:ℚ)/2) (p-1) = Centre.Q p 3 * Centre.Q p (-5) / Centre.Q p (-2) := by
    unfold Centre.Q
    norm_num at fthree ⊢
    convert fthree using 1 <;> ring_nf
  have c : (4:ℚ)^(p-1) = (Centre.Q p (-4)/Centre.Q p (-2))^2 := by
    unfold Centre.Q
    norm_num at pow ⊢
    convert pow using 1 <;> ring_nf
  unfold centerQ
  rw [center_formula9 h5]; simp only [pow_one]
  rw [e,f,g,reciprocal_pow_comm,c]
  field_simp [Q_ne h5]

theorem pfaff_nine_center_first (h5 : 5<p) :
    centerQ p 1 .IX * (Centre.Q p (-10)*Centre.Q p (-4)/Centre.Q p 6) =
      3*(q9Num false (Centre.Q p)/q9Den false (Centre.Q p)) := by
  rw [center9_q h5]
  simp only [q9Num,q9Den,Bool.false_eq_true,if_false]
  field_simp [Q_ne h5] <;> ring

theorem pfaff_nine_center_second (h5 : 5<p) :
    centerQ p 1 .IX * (Centre.Q p (-8)*Centre.Q p (-6)/(Centre.Q p 2*Centre.Q p 4)) =
      3*(q9Num true (Centre.Q p)/q9Den true (Centre.Q p)) := by
  rw [center9_q h5]
  simp only [q9Num,q9Den,if_true]
  field_simp [Q_ne h5] <;> ring

end Four.Tower.PrimePower.Pfaff

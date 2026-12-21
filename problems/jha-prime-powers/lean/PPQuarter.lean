import PPCenter
namespace Four.Tower.Centre
open Finset
variable {p : ℕ} [hp:Fact p.Prime]
/-- Half products indexed by the numerator of their quarter shift. -/
def Q (p : ℕ) (i : ℤ) : ℚ := E ((i:ℚ)*p/4) (p/2)

theorem Q_ne (h5 : 5<p) (i : ℤ) : Q p i ≠ 0 := by
  unfold Q E
  apply prod_ne_zero_iff.mpr
  intro j hj
  have hj := mem_range.mp hj
  have hj0 : (j:ℚ)+1 ≠ 0 := by positivity
  intro hz
  field_simp [hj0] at hz
  have eq : (4:ℤ)*(j+1)=(-i)*p := by
    exact_mod_cast (show (4:ℚ)*((j:ℚ)+1)=(-i:ℚ)*p by linear_combination hz)
  have hd : (p:ℤ) ∣ ((4*(j+1):ℕ):ℤ) := by
    push_cast; rw [eq]; exact dvd_mul_left _ _
  exact (hp.out.dvd_mul.mp (Int.natCast_dvd_natCast.mp hd)).elim
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

end Four.Tower.Centre

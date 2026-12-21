import SmallSix
import Packed
import Sylvester
import Large
import Origin

namespace DK72

/-- Unimodality for the coefficient recurrence (2.3), allowing empty boxes. -/
theorem conjecture_7_2 (m n : ℕ) : Unimodal (F m n) := by
  have ordered (a b : ℕ) (h : a ≤ b) : Unimodal (F a b) :=
    if ha : a ≤ 6 then either_six a b (by omega)
    else unimodal_of_curvature a b h
      (if hb : b ≤ 99 then Packed.square_central a b h hb
       else large_central a b (by omega) (by omega) h)
  exact if h : m ≤ n then ordered m n h
    else by rw [F_symm]; exact ordered n m (by omega)

/-- The equivalent assertion for the Gaussian expansion (2.2) at t = 1. -/
theorem conjecture_7_2_polynomial (m n : ℕ) :
    Unimodal (fun j => (original m n).coeff j) :=
  (original_unimodal_iff m n).mpr (conjecture_7_2 m n)
end DK72

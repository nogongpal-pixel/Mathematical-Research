import Four.Even
import Four.Chu

namespace Four.Ni

/-- The companion evaluation modulo the square, when n = 4 k + 1.
The extra denominator on the left is explicitly a unit. -/
theorem ni_even (k : ℕ) :
    let m := 2*k
    let q := ind m
    let Q := q^2
    IsUnit (poch (Q^2) (Q^2) k) ∧
    poch (Q^2) (Q^2) k ^ 2 *
      doubleSum q Q (fun j => Ring.inverse (poch Q Q j))
        (fun j => Ring.inverse (poch Q (-Q) j)) m =
      q^(m*(m+2)) * poch (Q^2) Q k ^ 2 := by
  let m := 2*k
  let q := ind m
  let x := q*(2-q*(q^2)^m)
  have hs := ind_square_zero m
  have hx : x*(q^2)^m = 1 := by
    unfold x q
    linear_combination -hs
  have hu (j : ℕ) (hj : j ≤ m) := Ring.mul_inverse_cancel _ (denominator_units m j hj).1
  have hv (j : ℕ) (hj : j ≤ m) := Ring.mul_inverse_cancel _ (denominator_units m j hj).2
  refine ⟨even_denom_unit k hu, ?_⟩
  have hw := watson_even (q^2) x _ _ k hx hu hv
  rw [double_eq q _ x _ _ m rfl hx hs hu, row_zero q _ x _ m rfl hx hs hu,
    mul_left_comm, hw]
  have e : m*(m+1)/2 = k*(m+1) := by
    rw [show m*(m+1) = 2*(k*(m+1)) by unfold m; ring, Nat.mul_div_cancel_left _ (by decide)]
  have s : (-1 : CQuot m)^m = 1 := by
    rw [show m = 2*k by rfl, pow_mul, neg_sq, one_pow, one_pow]
  rw [s, one_mul, ← mul_assoc, ← pow_add, ← pow_mul, e,
    show 2*(k*(m+1)+k) = m*(m+2) by unfold m; ring]

end Four.Ni

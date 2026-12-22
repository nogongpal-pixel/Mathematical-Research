import Four.Jet

/-! The third-order logarithm provides a generator of the nilpotent ideal. -/
namespace Four.GS

lemma log_coord {R : Type*} [CommRing R] [Algebra ℚ R] (t : R) (ht : t^4 = 0) :
    ∃ x : R, x^4 = 0 ∧ (∀ z : R, t ∣ z → x ∣ z) ∧ 1+t = Jet.exp3 x := by
  let u := algebraMap ℚ R (1/2)
  let v := algebraMap ℚ R (1/6)
  let a := -u + t * (2*u^2-v)
  let x := t * (1+t*a)
  have h2 : x^2 = t^2 - 2*u*t^3 := by
    linear_combination (a^2 + 2*(2*u^2-v)) * ht
  have h3 : x^3 = t^3 := by
    linear_combination (3 + 3*t*a + t^2*a^2)*a * ht
  have hex : t = x * (1 + u*x + v*x^2) := by
    linear_combination -u * h2 - v * h3
  refine ⟨x, by rw [show x = t * (1+t*a) from rfl, mul_pow, ht, zero_mul],
    fun _ hz => dvd_trans (show x ∣ t from ⟨_, hex⟩) hz, ?_⟩
  unfold Jet.exp3
  linear_combination hex

end Four.GS

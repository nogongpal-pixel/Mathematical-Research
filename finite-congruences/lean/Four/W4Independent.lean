import Four.W4IndependentData
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Independence of the three new projected equations

We exhibit integral assignments annihilated by every projected elementary
row. Testing a putative dependence on these assignments gives a triangular
system with diagonal entries −72, 36 and −72. -/
namespace Four.WeightFour.Projection

variable {K : Type*} [CommRing K]

theorem evalRow_congr {v w : ℕ → K} {r : Row}
    (he : ∀ i ∈ r, v i.1 = w i.1) : evalRow v r = evalRow w r := by
  induction r with
  | nil => rfl
  | cons e r ih =>
    simp only [List.forall_mem_cons] at he
    rw [evalRow, evalRow, he.1, ih he.2]

theorem evalRow_add (x y : ℕ → K) (r : Row) :
    evalRow (fun i => x i + y i) r = evalRow x r + evalRow y r := by
  induction r with
  | nil => simp [evalRow]
  | cons e r ih => simp only [evalRow, ih]; ring

theorem evalRow_mul (a : K) (x : ℕ → K) (r : Row) :
    evalRow (fun i => a * x i) r = a * evalRow x r := by
  induction r with
  | nil => simp [evalRow]
  | cons e r ih => simp only [evalRow, ih]; ring

theorem evalRow_cast (x : ℕ → ℤ) (r : Row) :
    evalRow (fun i => (x i : K)) r = ((evalRow x r : ℤ) : K) := by
  induction r with
  | nil => simp [evalRow]
  | cons e r ih =>
    simp only [evalRow, ih]
    simp

/-- Coordinates 187,190,192,239,240 are respectively A,B,C,16D,16E. -/
def model (A B C D E : K) (i : ℕ) : K :=
  A*witness187 i + B*witness190 i + C*witness192 i + D*witness239 i + E*witness240 i

theorem holds_model (A B C D E : K) : Holds (model A B C D E) := by
  intro r hr
  have h := List.all_eq_true.mp elementary_checked r hr
  simp only [testRow, Bool.and_eq_true, beq_iff_eq] at h
  unfold model
  simp only [evalRow_add, evalRow_mul, evalRow_cast]
  simp only [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2, Int.cast_zero, mul_zero, add_zero]

theorem model187 (A B C D E : K) : model A B C D E 187 = A := by
  rw [model,
    show witness187 187 = 1 by decide +kernel,
    show witness190 187 = 0 by decide +kernel,
    show witness192 187 = 0 by decide +kernel,
    show witness239 187 = 0 by decide +kernel,
    show witness240 187 = 0 by decide +kernel]
  push_cast
  ring

theorem model190 (A B C D E : K) : model A B C D E 190 = B := by
  rw [model,
    show witness187 190 = 0 by decide +kernel,
    show witness190 190 = 1 by decide +kernel,
    show witness192 190 = 0 by decide +kernel,
    show witness239 190 = 0 by decide +kernel,
    show witness240 190 = 0 by decide +kernel]
  push_cast
  ring

theorem model192 (A B C D E : K) : model A B C D E 192 = C := by
  rw [model,
    show witness187 192 = 0 by decide +kernel,
    show witness190 192 = 0 by decide +kernel,
    show witness192 192 = 1 by decide +kernel,
    show witness239 192 = 0 by decide +kernel,
    show witness240 192 = 0 by decide +kernel]
  push_cast
  ring

theorem model239 (A B C D E : K) : model A B C D E 239 = 16*D := by
  rw [model,
    show witness187 239 = 0 by decide +kernel,
    show witness190 239 = 0 by decide +kernel,
    show witness192 239 = 0 by decide +kernel,
    show witness239 239 = 16 by decide +kernel,
    show witness240 239 = 0 by decide +kernel]
  push_cast
  ring

theorem model240 (A B C D E : K) : model A B C D E 240 = 16*E := by
  rw [model,
    show witness187 240 = 0 by decide +kernel,
    show witness190 240 = 0 by decide +kernel,
    show witness192 240 = 0 by decide +kernel,
    show witness239 240 = 0 by decide +kernel,
    show witness240 240 = 16 by decide +kernel]
  push_cast
  ring

theorem model232 (A B C D E : K) : model A B C D E 232 = -18*D + 2*E := by
  rw [model,
    show witness187 232 = 0 by decide +kernel,
    show witness190 232 = 0 by decide +kernel,
    show witness192 232 = 0 by decide +kernel,
    show witness239 232 = -18 by decide +kernel,
    show witness240 232 = 2 by decide +kernel]
  push_cast
  ring

theorem model167 (A B C D E : K) : model A B C D E 167 = B := by
  rw [model,
    show witness187 167 = 0 by decide +kernel,
    show witness190 167 = 1 by decide +kernel,
    show witness192 167 = 0 by decide +kernel,
    show witness239 167 = 0 by decide +kernel,
    show witness240 167 = 0 by decide +kernel]
  push_cast
  ring

theorem model165 (A B C D E : K) : model A B C D E 165 = -A + B - 16*D - 16*E := by
  rw [model,
    show witness187 165 = -1 by decide +kernel,
    show witness190 165 = 1 by decide +kernel,
    show witness192 165 = 0 by decide +kernel,
    show witness239 165 = -16 by decide +kernel,
    show witness240 165 = -16 by decide +kernel]
  push_cast
  ring


end Four.WeightFour.Projection

namespace Four.WeightFour.Projection
variable {K : Type*} [Field K]

/-- No nonzero linear combination of the three displayed left-minus-right
forms vanishes on all solutions of the projected elementary equations.
In particular, no such combination lies in their row span. -/
theorem independent (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b c : K)
    (h : ∀ x : ℕ → K, Holds x →
      a * (4*x 232 - 2*x 240) +
      b * (36*x 167 + 4*x 192 + 2*x 240) +
      c * (72*x 165 - 40*x 192 - 32*x 240) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h36 : (36 : K) ≠ 0 := by
    rw [show (36 : K) = 2^2 * 3^2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have h72 : (72 : K) ≠ 0 := by
    rw [show (72 : K) = 2*36 by norm_num]
    exact mul_ne_zero h2 h36
  have h₁ := h _ (holds_model (-16) 0 0 1 0)
  have h₂ := h _ (holds_model 1 1 0 0 0)
  have h₃ := h _ (holds_model 1 0 0 0 0)
  simp only [model232, model240, model167, model192, model165] at h₁ h₂ h₃
  refine ⟨(mul_eq_zero_iff_left h72).mp ?_, (mul_eq_zero_iff_left h36).mp ?_,
    (mul_eq_zero_iff_left h72).mp ?_⟩
  · linear_combination -h₁
  · linear_combination h₂
  · linear_combination -h₃

theorem independent_prime {p : ℕ} [Fact p.Prime] (hp : 5 < p) (a b c : ZMod p)
    (h : ∀ x : ℕ → ZMod p, Holds x →
      a * (4*x 232 - 2*x 240) +
      b * (36*x 167 + 4*x 192 + 2*x 240) +
      c * (72*x 165 - 40*x 192 - 32*x 240) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have nz : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := fun n hn hnp =>
    fun hnz => Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff n p).mp hnz)
  exact independent (by simpa using nz 2 (by decide) (by omega))
    (by simpa using nz 3 (by decide) (by omega)) a b c h

end Four.WeightFour.Projection

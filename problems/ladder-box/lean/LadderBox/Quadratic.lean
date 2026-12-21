import LadderBox.BulkAverage
import LadderBox.ScalarZeta
import LadderBox.SingletonValue

/-! # The averaged quadratic coefficient

The complement involution on the pair of binomial counts interchanges
the low and high counts while reflecting both. Pairing the singleton
terms therefore only requires the first moment and the tie probability.
-/

noncomputable section
namespace LadderBox.Sector
open Finset

theorem average_congr {n : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ k p, k ≤ n → p ≤ n → f k p = g k p) : average n f = average n g := by
  unfold average
  exact sum_congr rfl fun k hk => sum_congr rfl fun p hp =>
    congrArg (_ * ·) (h k p (Nat.le_of_lt_succ (mem_range.mp hk))
      (Nat.le_of_lt_succ (mem_range.mp hp)))

theorem average_reflect (n : ℕ) (f : ℕ → ℕ → ℝ) :
    average n (fun k p => f (n-k) (n-p)) = average n f := by
  unfold average
  conv_rhs => rw [← sum_range_reflect _ (n+1)]
  refine sum_congr rfl fun k hk => ?_
  conv_rhs => rw [← sum_range_reflect _ (n+1)]
  refine sum_congr rfl fun p hp => ?_
  simp only [Nat.add_sub_cancel, Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hk)),
    Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hp))]

theorem average_tie (n : ℕ) :
    average n (fun k p => if k = p then 1 else 0) = tieMass n := by
  have h := diagWeight_sum (n := n) (Nat.zero_le n)
  simp only [Nat.sub_zero, diagWeight, Nat.add_zero] at h
  simp only [average, mul_ite, mul_one, mul_zero, sum_ite_eq]
  rw [tieMass, ← h, Finset.sum_div]
  exact sum_congr rfl fun k hk => if_pos hk

theorem average_min_count (n : ℕ) :
    average n (fun k p => (min k p : ℕ)) = (n:ℝ)*(1-tieMass n)/2 := by
  have h := average_affine n ((n:ℝ)/2) (1/2)
  refine Eq.trans (average_congr (g := fun k p =>
    (n:ℝ)/2 + 1/2*(2*(min k p : ℕ)-(n:ℝ))) (fun _ _ _ _ => by ring)) ?_
  rw [h]
  ring

/-- The quadratic bulk term, including its logarithm squared. -/
theorem average_G₂ (n : ℕ) (L : ℝ) :
    average n (fun k p => G₂ n (min k p) L) =
      ((n:ℝ)*(n+2)/2 - n^2*tieMass n)*zetaNat 2 + n*L^2/2 := by
  let a := ((n:ℝ)^2+n)/2*zetaNat 2
  let b := n*zetaNat 2
  let c := zetaNat 2/2 + L^2/2
  have hm : 2*(n:ℝ)-1 ≠ 0 := by
    cases n with
    | zero => norm_num
    | succ m => push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  apply mul_left_cancel₀ hm
  have h : average n (fun k p => G₂ n (min k p) L) =
      average n (fun k p => poly3 a b c 0 (2*(min k p:ℕ)-(n:ℝ))) :=
    average_congr fun k p _ _ => by unfold G₂ poly3 a b c; ring
  rw [h, average_poly3]
  unfold a b c
  ring

private theorem average_by_reflection {n : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ a b, a ≤ n → b ≤ n →
      f a b + f (n-a) (n-b) = g a b + g (n-a) (n-b)) :
    average n f = average n g := by
  have hh := average_congr (n := n)
    (f := fun a b => f a b + f (n-a) (n-b))
    (g := fun a b => g a b + g (n-a) (n-b)) h
  rw [average_add, average_add, average_reflect, average_reflect] at hh
  exact by linarith

private theorem average_reduced (n : ℕ) (a b c : ℝ) :
    average n (fun k p => a + b*(min k p : ℕ) + c*(if k=p then 1 else 0)) =
      a + b*((n:ℝ)*(1-tieMass n)/2) + c*tieMass n := by
  have h : average n (fun _ _ => a) = a := by simpa using average_affine n a 0
  rw [average_add, average_add, h, average_mul, average_mul, average_min_count, average_tie]

open OrderedGaps

/-- The four singleton weights in Section 6, evaluated simultaneously. -/
theorem average_singletonTotal (n : ℕ) (X Y Z W : ℝ) :
    average n (fun k p => singletonTotal n (min k p) (max k p) X Y Z W) =
      (n:ℝ)/2*(X+Y) + n*Z + n/2*((n+1)*tieMass n-1)*W := by
  let a := (n:ℝ)*(Y+Z) + n*(n-1)/2*W
  let b := X-Y-n*W
  let c := (n:ℝ)/2*(X-Y+W)
  calc
    _ = average n (fun k p => a + b*(min k p : ℕ) + c*(if k=p then 1 else 0)) := by
      apply average_by_reflection
      intro k p hk hp
      have h₁ : min (n-k) (n-p) = n - max k p := by omega
      have h₂ : max (n-k) (n-p) = n - min k p := by omega
      rw [h₁, h₂]
      by_cases h : k = p
      · subst p
        simp only [singletonTotal, min_self, max_self, if_true, Nat.cast_sub hk, a, b, c]
        ring
      · have h₃ : min k p ≠ max k p := by omega
        have h₄ : n - max k p ≠ n - min k p := by omega
        have h₅ : n - k ≠ n - p := by omega
        simp only [singletonTotal, if_neg h, if_neg h₃, if_neg h₄, if_neg h₅,
          Nat.cast_sub (show max k p ≤ n by omega),
          Nat.cast_sub (show min k p ≤ n by omega), a, b, c]
        ring
    _ = _ := by
      rw [average_reduced]
      unfold a b c
      ring

/-- The evaluated difference between the mean bulk coefficient and twice
the mean contribution of the singleton gaps. -/
theorem quadratic_A5_split (n : ℕ) {x : ℝ} (hx : 0 < x) :
    average n (fun k p => G₂ n (min k p) (Real.log x)) -
      2*average n (fun k p => singletonTotal n (min k p) (max k p)
        (Scalar.I x) (Scalar.I x⁻¹) (zetaNat 2/2) (zetaNat 2)) =
      ((n:ℝ)*(n-2)/2 - (2*n+1)*n*tieMass n)*zetaNat 2 := by
  rw [average_G₂, average_singletonTotal, Scalar.I_inversion_zeta hx]
  ring

/-- Equation (A.5) in the normalization of (1), after using the singleton
table and averaging over the two independent binomial counts. -/
theorem quadratic_A5 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    average n (fun k p => G₂ n (min k p) (Real.log x) -
      2*singletonTotal n (min k p) (max k p) (Scalar.I x) (Scalar.I x⁻¹)
        (zetaNat 2/2) (zetaNat 2)) =
      ((n:ℝ)*(n-2)/2 - (2*n+1)*n*tieMass n)*zetaNat 2 := by
  rw [average_sub, average_mul, quadratic_A5_split n hx]

end LadderBox.Sector
end

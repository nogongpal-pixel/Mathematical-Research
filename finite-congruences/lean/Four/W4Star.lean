import Four.W4StarCore

/-! # Evaluation and linearity of the finite primitives -/

noncomputable section
namespace Four.WeightFour
open Finset Polynomial
variable {K : Type*} [Field K] {p : ℕ}

private theorem deg_minus : (1-X : K[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)

private theorem deg_plus : (1+X : K[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (by simp)

private theorem ker_bound (p k : ℕ) :
    ((1-X : K[X])^k).natDegree ≤ k ∧ ((1+X : K[X])^(p-k)).natDegree ≤ p-k := by
  constructor <;> apply natDegree_pow_le.trans
  · simpa only [mul_one] using Nat.mul_le_mul_left k (deg_minus (K := K))
  simpa only [mul_one] using Nat.mul_le_mul_left (p-k) (deg_plus (K := K))

theorem deg_starP (p : ℕ) (f : ℕ → K) : (starP p f).natDegree ≤ p := by
  unfold starP
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add, Weight.kernel]
  exact natDegree_mul_le.trans ((Nat.add_le_add (ker_bound (K := K) p k).1
    (ker_bound (K := K) p k).2).trans (Nat.add_sub_of_le (mem_range.mp hk).le).le)

private theorem kernel_coeff {k : ℕ} (hk : k ≤ p) :
    (Weight.kernel K p k).coeff p = (-1 : K)^k := by
  have h (n : ℕ) : ((1-X : K[X])^n).coeff n = (-1 : K)^n := by
    simpa [coeff_one] using (coeff_pow_of_natDegree_le (m := n) (deg_minus (K := K)))
  have e (n : ℕ) : ((1+X : K[X])^n).coeff n = (1 : K) := by
    simpa [coeff_one] using (coeff_pow_of_natDegree_le (m := n) (deg_plus (K := K)))
  simpa only [Nat.add_sub_of_le hk, h, e, mul_one, Weight.kernel] using
    coeff_mul_add_eq_of_natDegree_le (ker_bound (K := K) p k).1 (ker_bound (K := K) p k).2

theorem tr_top (p : ℕ) (f : ℕ → K) : tr p f p = pt p f (-1) := by
  simp only [tr, starP, pt, finset_sum_coeff, coeff_C_mul]
  exact sum_congr rfl fun k hk => congrArg (f k * ·) (kernel_coeff (mem_range.mp hk).le)

private theorem eval_star (p : ℕ) (f : ℕ → K) (z : K) (hz : 1+z ≠ 0) :
    (1+z)^p * pt p f ((1-z)/(1+z)) = eval z (starP p f) := by
  simp only [pt, mul_sum, starP, Weight.kernel, eval_finset_sum, eval_mul, eval_C, eval_pow,
    eval_sub, eval_one, eval_add, eval_X]
  refine sum_congr rfl fun k hk => ?_
  rw [div_pow, pow_sub₀ _ hz (mem_range.mp hk).le]
  ring

/-- Include the top coefficient, which is invisible to the derivative. -/
theorem star_eval (_hp : 5 < p) (f : ℕ → K) (z : K) (hz : 1+z ≠ 0) :
    (1+z)^p * pt p f ((1-z)/(1+z)) = pt p (tr p f) z + z^p * pt p f (-1) := by
  rw [eval_star p f z hz, Polynomial.eval_eq_sum_range' (Nat.lt_succ.mpr (deg_starP p f)),
      sum_range_succ, ← tr_top p f, mul_comm (z^p)]
  rfl

theorem pt_seed (hp : 5 < p) (z : K) : pt p seed z = 1 := by
  simp [pt, seed, show 0 < p by omega]

theorem pt_add (p : ℕ) (f g : ℕ → K) (z : K) :
    pt p (f + g) z = pt p f z + pt p g z := by
  simp [pt, add_mul, sum_add_distrib]

theorem pt_sub (p : ℕ) (f g : ℕ → K) (z : K) :
    pt p (f - g) z = pt p f z - pt p g z := by
  simp [pt, sub_mul, sum_sub_distrib]

theorem pt_smul (p : ℕ) (c : K) (f : ℕ → K) (z : K) :
    pt p (c • f) z = c * pt p f z := by
  simp [pt, mul_assoc, mul_sum]

theorem op_add (a : K) (f g : ℕ → K) :
    op a (f + g) = op a f + op a g :=
  funext fun n => by simp [op, add_mul, sum_add_distrib, mul_add, add_div]

theorem op_sub (a : K) (f g : ℕ → K) :
    op a (f - g) = op a f - op a g :=
  funext fun n => by simp [op, sub_mul, sum_sub_distrib, mul_sub, sub_div]

theorem op_smul (a c : K) (f : ℕ → K) :
    op a (c • f) = c • op a f :=
  funext fun n => by
    simp only [op, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
    rw [mul_left_comm, mul_div_assoc]

theorem jj_add (f g : ℕ → K) : jj (f + g) = jj f + jj g := by
  rw [jj, op_add, op_add, add_sub_add_comm, jj, jj]

theorem jj_sub (f g : ℕ → K) : jj (f - g) = jj f - jj g := by
  rw [jj, op_sub, op_sub, sub_sub_sub_comm, jj, jj]

theorem jj_smul (c : K) (f : ℕ → K) : jj (c • f) = c • jj f := by
  rw [jj, op_smul, op_smul, jj, smul_sub]

theorem kk_add (f g : ℕ → K) : kk (f + g) = kk f + kk g :=
  funext fun n => by simp [kk, add_div]

theorem kk_sub (f g : ℕ → K) : kk (f - g) = kk f - kk g :=
  funext fun n => by simp [kk, sub_div]

theorem kk_smul (c : K) (f : ℕ → K) : kk (c • f) = c • kk f :=
  funext fun n => by simp [kk, mul_div_assoc]

end Four.WeightFour
end

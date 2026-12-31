module

public import MirrorPeriods.Index.Sylvester

/-!
# Positive integral weights, closure and the Calabi–Yau degree sum
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- The weight after following all arrows of a path of loop exponents. -/
def endpoint : List ℤ → ℤ → ℤ → ℤ
  | [], _, x => x
  | b :: a, d, x => endpoint a d (d-b*x)

/-- Each entry satisfies βᵢ wᵢ + wᵢ₊₁ = d. The final endpoint is omitted. -/
def weightsWalk : List ℤ → ℤ → ℤ → List ℤ
  | [], _, _ => []
  | b :: a, d, x => x :: weightsWalk a d (d-b*x)

variable {e k n : ℕ} {d x : ℤ} {a : List ℤ}

theorem endpoint_append (a b : List ℤ) (d x : ℤ) :
    endpoint (a ++ b) d x = endpoint b d (endpoint a d x) := by
  induction a generalizing x <;> simp_all only [List.nil_append, List.cons_append, endpoint]

theorem weightsWalk_append (a b : List ℤ) (d x : ℤ) :
    weightsWalk (a ++ b) d x = weightsWalk a d x ++ weightsWalk b d (endpoint a d x) := by
  induction a generalizing x <;> simp_all only [List.nil_append, List.cons_append,
    endpoint, weightsWalk]

theorem endpoint_formula (a : List ℤ) (d x : ℤ) :
    endpoint a d x = (-1:ℤ)^a.length * (a.prod*(x-d)+B a.reverse*d) := by
  induction a generalizing x with
  | nil => simp [endpoint, B]
  | cons b a ih =>
    simp only [endpoint, ih, List.reverse_cons, B_single, List.prod_reverse,
      List.prod_cons, List.length_cons, pow_succ]
    ring

theorem weightsWalk_sum (a : List ℤ) (d x : ℤ) :
    (weightsWalk a d x).sum = (-1:ℤ)^a.length *
      ((B a-a.prod)*x + (T a-B a-B a.reverse+a.prod)*d) := by
  induction a generalizing x with
  | nil => simp [weightsWalk, T, B]
  | cons b a ih =>
    have hsq : ((-1:ℤ)^a.length)^2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    simp only [weightsWalk, List.sum_cons, ih, T.eq_2, B.eq_2, List.reverse_cons,
      B_single, List.prod_reverse, List.prod_cons, List.length_cons, pow_succ]
    linear_combination -x*hsq

theorem weightsWalk_positive (hb : ∀ b ∈ a, 2 ≤ b)
    (ht : 0 < endpoint a d x ∧ endpoint a d x < d) :
    (0 < x ∧ x < d) ∧ ∀ w ∈ weightsWalk a d x, 0 < w ∧ w < d := by
  induction a generalizing x with
  | nil => simpa [endpoint, weightsWalk] using ht
  | cons b a ih =>
    rw [List.forall_mem_cons] at hb
    obtain ⟨hy,hs⟩ := ih hb.2 ht
    have hx : 0 < x := pos_of_mul_pos_right (show 0 < b*x by omega) (by omega)
    have hu : x < d := (le_mul_of_one_le_left hx.le (show 1 ≤ b by omega)).trans_lt (by omega)
    rw [weightsWalk, List.forall_mem_cons]
    exact ⟨⟨hx,hu⟩,⟨hx,hu⟩,hs⟩

theorem word_length (e k : ℕ) : (word e k).length = 2*k := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [word_succ, pair, List.length_append, ih]
    simp; omega

theorem word_exponents (e k : ℕ) : ∀ b ∈ word e k, 2 ≤ b := by
  induction k generalizing e with
  | zero => simp [word, sequence]
  | succ k ih =>
    rw [word_succ, pair, List.forall_mem_append]
    refine ⟨ih _, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_,syl_ge e⟩
    have ht : 1 ≤ B (word (e+1) k) := by
      change 1 ≤ (readWord (word (e+1) k)).t
      rw [read_word]
      exact (bounds _ _).t
    have hx : 1 ≤ syl e-1 := base_one e
    have hu := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx (n := 2)) ht
    unfold extra
    omega

/-- Weighted degree D′ of the hypersurface. -/
def loopDegree (n : ℕ) := multiplier n * U n

/-- Loop weights beginning immediately after the last exponent. -/
def loopWeights (n : ℕ) := weightsWalk (loop n) (loopDegree n) (loopDegree n - vPrime n)

theorem row_den_ge (n : ℕ) : 2 ≤ (row n).den := by
  rcases row_cases n with h | h <;> rw [h] <;> decide

theorem degree_large (n : ℕ) : (data n).P + 2 ≤ loopDegree n := by
  have hs : Bounds (startX n) (data n) := bounds _ _
  have hη := multiplier_pos n
  have hδ := row_den_ge n
  have hp : (data n).P ≤ multiplier n * (data n).P :=
    le_mul_of_one_le_left (show 0 < (data n).P from hs.P).le hη
  have ht := hδ.trans (le_mul_of_one_le_right (by omega) hs.t)
  apply le_trans _ (le_mul_of_one_le_left (U_pos n).le (show 1 ≤ multiplier n from hη))
  unfold U
  omega

theorem degree_pos (n : ℕ) : 0 < loopDegree n := mul_pos (multiplier_pos _) (U_pos _)

theorem bPrime_large (n : ℕ) : 2 ≤ bPrime n := by
  have hs : Bounds (startX n) (data n) := bounds _ _
  have hδ := row_den_ge n
  have hU : (row n).den ≤ U n := by
    unfold U
    exact le_trans (le_mul_of_one_le_right (by omega) hs.t)
      (le_add_of_nonneg_left (mul_pos (multiplier_pos n) hs.P).le)
  have hh := hU.trans (le_mul_of_one_le_left (U_pos n).le (one_le_pow₀
    (show 1 ≤ multiplier n from multiplier_pos n) (n := 2)))
  suffices 1 < bPrime n by omega
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (row n).den by omega)
  rw [b_U,mul_one]
  omega

theorem vPrime_large (n : ℕ) : 2 ≤ vPrime n := by
  have hs : Bounds (startX n) (data n) := bounds _ _
  have hm := (degree_large n).trans (le_mul_of_one_le_right (degree_pos n).le hs.g)
  suffices 1 < vPrime n by omega
  apply lt_of_mul_lt_mul_left _ (show 0 < (data n).P from hs.P).le
  rw [mul_one, P_v]
  unfold loopDegree at hm
  omega

theorem loop_exponents (n : ℕ) : ∀ b ∈ loop n, 2 ≤ b := by
  rw [loop,List.forall_mem_append]
  exact ⟨word_exponents _ _, by simp [bPrime_large, row_den_ge, vPrime_large]⟩

theorem loop_length (n : ℕ) : (loop n).length = 2*count n + 3 := by
  simp [loop,exponents,word_length]

theorem loop_variable_count (hn : 2 ≤ n) :
    (loop n).length + (if n%2 = 1 then 0 else 1) = n+2 := by
  have h := dimension_eq n hn
  rw [loop_length]
  split <;> rename_i hr <;> simp [row, hr, odd, even] at h <;> omega

theorem loop_prod (n : ℕ) : 1 + (loop n).prod = loopDegree n * mPrime n := by
  have hp : (exponents n).prod = (data n).P := congrArg State.P (read_exponents n)
  rw [loop, List.prod_append, hp, loopDegree, ← determinant]
  simp only [List.prod_cons, List.prod_nil]
  ring

theorem m_as_B (n : ℕ) : mPrime n = B ((row n).den :: bPrime n :: (exponents n).reverse) := by
  have hg : B (exponents n).reverse = (data n).g := congrArg State.g (read_exponents n)
  have hl : (-1:ℤ)^(exponents n).length = 1 := even_length _ _
  rw [B, B, hg, List.length_cons, List.length_reverse, pow_succ, hl, m_loop, multiplier]
  ring

theorem paired_endpoint (n : ℕ) :
    endpoint (exponents n) (loopDegree n) (loopDegree n-vPrime n) = 1 := by
  have hp : (exponents n).prod = (data n).P := congrArg State.P (read_exponents n)
  have hg : B (exponents n).reverse = (data n).g := congrArg State.g (read_exponents n)
  have hl : (-1:ℤ)^(exponents n).length = 1 := even_length _ _
  rw [endpoint_formula, hp, hg, hl, loopDegree]
  linear_combination -P_v n

theorem delta_endpoint (n : ℕ) :
    loopDegree n - (row n).den * (loopDegree n - bPrime n) = 1 := by
  have hh := b_U n
  unfold loopDegree multiplier at *
  linear_combination hh

theorem loop_endpoint (n : ℕ) :
    endpoint (loop n) (loopDegree n) (loopDegree n-vPrime n) = loopDegree n-vPrime n := by
  rw [loop, endpoint_append, paired_endpoint]
  simp [endpoint, delta_endpoint]

theorem loop_weights_split (n : ℕ) :
    loopWeights n =
      weightsWalk (exponents n) (loopDegree n) (loopDegree n-vPrime n)
        ++ [1, loopDegree n-bPrime n, 1] := by
  rw [loopWeights, loop, weightsWalk_append, paired_endpoint]
  simp [weightsWalk, delta_endpoint]

theorem loop_first (n : ℕ) :
    0 < loopDegree n-vPrime n ∧ loopDegree n-vPrime n < loopDegree n := by
  have hs : Bounds (startX n) (data n) := bounds _ _
  have hp := hs.P
  have hd := degree_large n
  exact (weightsWalk_positive (word_exponents _ _) (a := exponents n)
    (x := loopDegree n-vPrime n) (d := loopDegree n) (by rw [paired_endpoint]; omega)).1

theorem loop_weights_positive (n : ℕ) :
    ∀ w ∈ loopWeights n, 0 < w ∧ w < loopDegree n := by
  apply (weightsWalk_positive (loop_exponents n) _).2
  rw [loop_endpoint]
  exact loop_first n

theorem loop_weights_primitive (n : ℕ) : 1 ∈ loopWeights n := by
  simp [loop_weights_split]

theorem paired_weights_sum (n : ℕ) :
    (weightsWalk (exponents n) (loopDegree n) (loopDegree n-vPrime n)).sum =
      loopDegree n * T (exponents n) - vPrime n*(data n).t - 1 := by
  have hp : (exponents n).prod = (data n).P := congrArg State.P (read_exponents n)
  have hg : B (exponents n).reverse = (data n).g := congrArg State.g (read_exponents n)
  have ht : B (exponents n) = (data n).t := congrArg State.t (read_exponents n)
  have hl : (-1:ℤ)^(exponents n).length = 1 := even_length _ _
  rw [weightsWalk_sum, hp, hg, ht, hl, loopDegree]
  linear_combination P_v n

theorem tail_identity (n : ℕ) :
    (row n).den * (loopDegree n * T (exponents n) - vPrime n * (data n).t) =
      multiplier n*((data n).P-1)+(row n).den*(data n).t := by
  have hw : (startX n-1)*(data n).g*(data n).t-1 =
      (data n).P*w (startX n) (exponents n) := product_w _ _
  have hg : B (exponents n).reverse = (data n).g := congrArg State.g (read_exponents n)
  rw [vPrime, hg, loopDegree, U]
  rw [w] at hw
  rw [start_identity] at hw ⊢
  linear_combination -multiplier n * hw

/-- The loop contributes U. In even dimension the isolated square contributes U more. -/
theorem loop_weights_sum (n : ℕ) : (loopWeights n).sum = U n := by
  rw [loop_weights_split, List.sum_append, paired_weights_sum]
  simp only [List.sum_cons,List.sum_nil]
  apply mul_left_cancel₀ (row_den n)
  have h₁ := tail_identity n
  have h₂ := delta_endpoint n
  have h₃ : U n = multiplier n*(data n).P+(row n).den*(data n).t := rfl
  unfold loopDegree multiplier at *
  linear_combination h₁ - h₂ - h₃

def allWeights (n : ℕ) : List ℤ :=
  if n%2 = 1 then loopWeights n else U n :: loopWeights n

theorem weights_sum (n : ℕ) : (allWeights n).sum = loopDegree n := by
  unfold allWeights loopDegree multiplier row
  split <;> simp [even, odd, loop_weights_sum, two_mul]

theorem weights_primitive (n : ℕ) : 1 ∈ allWeights n := by
  unfold allWeights; split <;> simp [loop_weights_primitive]

theorem weights_positive (n : ℕ) : ∀ w ∈ allWeights n, 0 < w ∧ w < loopDegree n := by
  unfold allWeights
  split
  · exact loop_weights_positive n
  rename_i hn
  rw [List.forall_mem_cons]
  refine ⟨⟨U_pos n, ?_⟩, loop_weights_positive n⟩
  simpa [loopDegree, multiplier, row, hn, even, two_mul] using U_pos n

end MirrorPeriods.Index

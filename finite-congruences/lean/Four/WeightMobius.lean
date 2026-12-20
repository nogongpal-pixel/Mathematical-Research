import Four.Weight
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The polynomial argument for Jha §10(3).

The involution is cleared throughout, so every identity lives in K[X]. The
operator (1-X²)d/dX acts diagonally on the cleared monomials. First telescope
two parity-restricted geometric sums, then establish the transformed logarithm
identity by differentiation and its values at 0 and 1. Finally evaluate at
i and -i, where i² = -1, and descend.
-/

namespace Four.Weight
open Finset Polynomial

/-- Write a triangular sum as a sum of rows. -/
lemma sum_rows {M : Type*} [AddCommMonoid M] (p : ℕ) (f : ℕ × ℕ → M) :
    ∑ jk ∈ triangle p, f jk = ∑ j ∈ Ico 1 p, ∑ k ∈ Ico (j+1) p, f (j,k) := by
  rw [triangle, sum_filter, sum_product]
  apply sum_congr rfl
  intro j hj
  change (∑ k ∈ Ico 1 p, if j < k then f (j,k) else 0) = _
  rw [← sum_filter]
  have t : (Ico 1 p).filter (fun k => j < k) = Ico (j+1) p := by
    ext
    simp only [mem_filter,mem_Ico]
    omega
  rw [t]

section Geo
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

noncomputable def transLog (K : Type*) [Field K] (p r : ℕ) : K[X] :=
  ∑ j ∈ Ico 1 p, C ((j:K)⁻¹ ^ r) * kernel K p j

omit [Fact p.Prime] in
lemma castNZ {k : ℕ} (hk : 0 < k) (hk' : k < p) : (k:K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact Nat.not_dvd_of_pos_of_lt hk hk'

omit [Fact p.Prime] [CharP K p] in
lemma txNZ : (1-X^2 : K[X]) ≠ 0 := by
  intro e
  have h := congrArg (eval (0:K)) e
  simp at h

omit [Fact p.Prime] in
/-- The cleared monomials have eigenvalues -2k for (1-X²)d/dX. -/
lemma tker {k : ℕ} (hk : k ≤ p) :
    (1-X^2) * derivative (kernel K p k) = -2 * C (k : K) * kernel K p k := by
  have hx (A : K[X]) (n : ℕ) : A * derivative (A^n) = C (n : K) * A^n * derivative A := by
    cases n with
    | zero => simp
    | succ n => rw [derivative_pow_succ, pow_succ, Nat.cast_succ]; ring
  have a := hx (1-X) k
  have b := hx (1+X) (p-k)
  rw [Nat.cast_sub hk, CharP.cast_eq_zero K p, zero_sub, map_neg] at b
  simp only [map_sub,map_add,derivative_one,derivative_X] at a b
  unfold kernel
  rw [derivative_mul]
  linear_combination (1+X)^(p-k) * (1+X) * a + (1-X)^k * (1-X) * b

omit [Fact p.Prime] in
lemma dn :
    (1-X^2) * derivative (transLog K p 2) = -2 * transLog K p 1 := by
  simp only [transLog,derivative_sum,derivative_C_mul,mul_sum,pow_one]
  apply sum_congr rfl
  intro j hj
  obtain ⟨h,h'⟩ := mem_Ico.mp hj
  rw [mul_left_comm, tker h'.le, map_pow]
  have a : C (j : K)⁻¹ * C (j : K) = 1 := by rw [← map_mul,inv_mul_cancel₀ (castNZ h h'),map_one]
  linear_combination -2 * C (j : K)⁻¹ * kernel K p j * a

lemma telescope {G : Type*} [AddCommGroup G] (F : ℕ → G) {j p : ℕ} (h : j < p) :
    ∑ k ∈ Ico (j+1) p, (F (k-1) - F k) = F j - F (p-1) := by
  have e := Finset.sum_Ico_sub (fun n => -F (n-1)) (show j+1 ≤ p by omega)
  simpa only [Nat.add_sub_cancel,sub_neg_eq_add,neg_add_eq_sub] using e

omit [Fact p.Prime] [CharP K p] in
lemma adjacent {k : ℕ} (hk : 0 < k) (hk' : k ≤ p) :
    (1-X) * kernel K p (k-1) = (1+X) * kernel K p k := by
  obtain _|k := k
  · contradiction
  simp only [kernel,Nat.add_sub_cancel,show p-k = p-(k+1)+1 by omega]
  rw [pow_succ, pow_succ (1-X)]
  ring

omit [Fact p.Prime] [CharP K p] in
/-- A parity-dependent telescoping primitive of the cleared geometric sum. -/
lemma geometric {j : ℕ} (h : j < p) :
    2 * X * (∑ k ∈ Ico (j+1) p, C (oddGap K j k) * kernel K p k) =
      (1-X^2) * kernel K p j -
      (if j%2=(p-1)%2 then (1-X^2) else (1-X)^2) * kernel K p (p-1) := by
  let F (k : ℕ) := (if j%2=k%2 then (1-X^2) else (1-X)^2) * kernel K p k
  have r : F j = (1-X^2) * kernel K p j := by simp [F]
  rw [mul_sum, ← r]
  change _ = F j - F (p-1)
  rw [← telescope F h]
  apply sum_congr rfl
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  have e := adjacent (K:=K) (by omega : 0 < k) h₂.le
  by_cases q : j%2=k%2
  · simp only [F,oddGap,if_pos q,if_neg (by omega : j%2≠(k-1)%2),map_zero]
    linear_combination -(1-X) * e
  · simp only [F,oddGap,if_neg q,if_pos (by omega : j%2=(k-1)%2),map_ofNat]
    linear_combination -(1+X) * e

omit [Fact p.Prime] [CharP K p] in
/-- The monomial counterpart of the preceding geometric sum. -/
lemma geometricX {j : ℕ} (h : j < p) :
    (1-X^2) * (∑ k ∈ Ico (j+1) p, C (oddGap K j k) * X^(k-1)) =
      2 * ((X : K[X])^j - (if j%2=(p-1)%2 then X^(p-1) else X^p)) := by
  let F (k : ℕ) := 2 * (if j%2=k%2 then (X:K[X])^k else X^(k+1))
  have r : F j = 2 * X^j := by simp [F]
  have s : F (p-1) = 2 * (if j%2=(p-1)%2 then X^(p-1) else X^p) := by
    simp only [F,show p-1+1=p by omega]
  rw [mul_sum,mul_sub, ← r, ← s,← telescope F h]
  apply sum_congr rfl
  intro k hk
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  by_cases q : j%2=k%2
  · simp only [F,oddGap,if_pos q,if_neg (by omega : j%2≠(k-1)%2),map_zero,
       show k-1+1=k by omega]
    ring
  · simp only [F,oddGap,if_neg q,if_pos (by omega : j%2=(k-1)%2),map_ofNat]
    rw [show k+1=k-1+2 by omega,pow_add]
    ring

end Geo

section Log
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

noncomputable def Q (K : Type*) [Field K] (p : ℕ) : K[X] :=
  ∑ j ∈ Ico 1 p, C (oddFirst K j * (j:K)⁻¹) * (X^j-X^p)

/-- Derivative of the transformed logarithm. -/
lemma tlog : (1-X^2) * derivative (transLog K p 1) = 2 * (1-X^(p-1)) := by
  have hp := (Fact.out : p.Prime).pos
  let F (k : ℕ) := (1-X) * kernel K p k
  have hf : F 0 = (1-X) * (1+X^p) := by simp [F,kernel, add_pow_char]
  have hg : F (p-1) = (1+X) * (1-X^p) := by
    unfold F
    rw [adjacent hp (le_refl p)]
    simp [kernel, sub_pow_char]
  apply mul_left_cancel₀ (neg_ne_zero.mpr X_ne_zero)
  calc
    _ = ∑ j ∈ Ico (0+1) p, (F (j-1)-F j) := by
      simp only [transLog,derivative_sum,derivative_C_mul,mul_sum,pow_one]
      apply sum_congr rfl
      intro j hj
      obtain ⟨h,h'⟩ := mem_Ico.mp hj
      unfold F
      rw [adjacent h h'.le,mul_left_comm (1-X^2), tker h'.le]
      have a : C (j : K)⁻¹ * C (j : K) = 1 := by
        rw [← map_mul,inv_mul_cancel₀ (castNZ h h'),map_one]
      linear_combination 2 * X * kernel K p j * a
    _ = _ := by
      rw [telescope _ hp,hf,hg]
      have z : (X:K[X]) ^ (p-1) * X = X^p := by
        rw [←pow_succ,show p-1+1=p by omega]
      linear_combination -2 * z

omit [Fact p.Prime] in
lemma tq (hp : p%4=3) : (1-X^2) * derivative (Q K p) = 2 * (1-X^(p-1)) := by
  have a := geometricX (K:=K) (show 0 < p by omega)
  rw [if_pos (by omega : 0%2=(p-1)%2),pow_zero] at a
  rw [← a, Q, derivative_sum]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨h,h'⟩ := mem_Ico.mp hk
  have z : oddGap K 0 k = oddFirst K k := by
    unfold oddGap oddFirst
    split_ifs <;> first | rfl | omega
  rw [derivative_C_mul,map_sub,derivative_X_pow,derivative_X_pow,CharP.cast_eq_zero K p,
      map_zero,zero_mul,sub_zero, ← mul_assoc,← map_mul,mul_assoc,
      inv_mul_cancel₀ (castNZ h h'),mul_one,z]

omit [CharP K p] [Fact p.Prime] in
lemma deglog : (transLog K p 1).natDegree ≤ p := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have h₁ : (1-X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h₂ : (1+X : K[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  unfold kernel
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h₁))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h₂))).trans (by
      have := mem_Ico.mp hj
      simp only [mul_one]
      omega))

omit [CharP K p] [Fact p.Prime] in
lemma degQ : (Q K p).natDegree ≤ p := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_X_pow, natDegree_X_pow]
  exact max_le (mem_Ico.mp hj).2.le le_rfl

/-- Derivatives determine the logarithms up to a constant and a multiple of X^p. -/
lemma logEq (hp : p%4=3) (h : ∑ j ∈ Ico 1 p, (j:K)⁻¹ = 0) :
    transLog K p 1 = Q K p := by
  have hd : derivative (transLog K p 1 - Q K p) = 0 := by
    apply mul_left_cancel₀ txNZ
    rw [map_sub,mul_sub,tlog,tq hp,sub_self,mul_zero]
  have hdeg : (transLog K p 1 - Q K p).natDegree ≤ p :=
    (natDegree_sub_le _ _).trans (max_le deglog degQ)
  have c := constants _ hd hdeg
  have h0 : eval 0 (transLog K p 1 - Q K p) = 0 := by
    rw [eval_sub, transLog, Q, eval_finset_sum,eval_finset_sum]
    have a : ∀ j ∈ Ico 1 p, eval 0 (C (oddFirst K j * (j:K)⁻¹) * (X^j-X^p)) = 0 := by
      intro j hj
      simp [zero_pow (show p≠0 by omega), zero_pow (show j≠0 by have := mem_Ico.mp hj; omega)]
    rw [sum_eq_zero a, sub_zero]
    simpa [kernel] using h
  have h1 : eval 1 (transLog K p 1 - Q K p) = 0 := by
    rw [eval_sub, transLog, Q, eval_finset_sum,eval_finset_sum]
    have a : ∀ j ∈ Ico 1 p, eval 1 (C ((j:K)⁻¹ ^ 1) * kernel K p j) = 0 := by
      intro j hj
      simp [kernel,zero_pow (show j≠0 by have := mem_Ico.mp hj; omega)]
    rw [sum_eq_zero a]
    simp
  rw [h0,map_zero,zero_add] at c
  have e := congrArg (eval (1:K)) c
  rw [h1] at e
  simp at e
  rw [coeff_sub,← e,map_zero,zero_mul] at c
  exact sub_eq_zero.mp c

end Log

section Deriv
variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

omit [CharP K p] in
/-- The parity sums of inverse squares cancel both boundary terms. -/
lemma boundary (hp : p%4=3) (h0 : Z K p 2 0 + Z K p 2 2 = 0)
    (h1 : Z K p 2 1 + Z K p 2 3 = 0) (a b : K[X]) :
    ∑ j ∈ Ico 1 p, C ((j : K)⁻¹ ^ 2) * (if j%2=(p-1)%2 then a else b) = 0 := by
  calc
    _ = C (Z K p 2 0 + Z K p 2 2) * a + C (Z K p 2 1 + Z K p 2 3) * b := by
      simp only [Z,← sum_add_distrib,map_sum,sum_mul]
      apply sum_congr rfl
      intro j hj
      have t : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
      rcases t with t|t|t|t
      · rw [if_pos (by omega : j%2=(p-1)%2)]; simp [t]
      · rw [if_neg (by omega : j%2≠(p-1)%2)]; simp [t]
      · rw [if_pos (by omega : j%2=(p-1)%2)]; simp [t]
      · rw [if_neg (by omega : j%2≠(p-1)%2)]; simp [t]
    _ = 0 := by rw [h0,h1]; simp

lemma amRow {j : ℕ} (hj : j < p) :
    (1-X^2) * (X * derivative
      (∑ k ∈ Ico (j+1) p, C (oddGap K j k * wy K (j,k)) * kernel K p k)) =
    -(1-X^2) * (C ((j:K)⁻¹^2) * kernel K p j) +
    C ((j:K)⁻¹^2) * (if j%2=(p-1)%2 then (1-X^2) else (1-X)^2) * kernel K p (p-1) := by
  calc
    _ = -C ((j:K)⁻¹^2) * (2*X * ∑ k ∈ Ico (j+1) p,
            C (oddGap K j k) * kernel K p k) := by
      simp only [derivative_sum,derivative_C_mul,mul_sum]
      apply sum_congr rfl
      intro k hk
      obtain ⟨h,h'⟩ := mem_Ico.mp hk
      have nz : (k : K) ≠ 0 := castNZ (by omega) h'
      have a : C (oddGap K j k * wy K (j,k)) * C (k:K) =
          C (oddGap K j k) * C ((j:K)⁻¹ ^ 2) := by
        rw [← map_mul,← map_mul]
        congr 1
        simp only [wy,mul_assoc,inv_mul_cancel₀ nz,mul_one]
      rw [mul_left_comm (1-X^2),mul_left_comm (1-X^2),tker h'.le]
      linear_combination -2 * X * kernel K p k * a
    _ = _ := by rw [geometric hj]; ring

/-- The transformed A satisfies the first differential identity. -/
lemma am (hp : p%4=3) (h0 : Z K p 2 0 + Z K p 2 2 = 0)
    (h1 : Z K p 2 1 + Z K p 2 3 = 0) :
    X * derivative (transformed p (triangle p) (wy K)) = -transLog K p 2 := by
  apply mul_left_cancel₀ txNZ
  rw [transformed,sum_rows,derivative_sum,mul_sum,mul_sum]
  have t := boundary hp h0 h1 (1-X^2) ((1-X)^2)
  rw [mul_neg,← neg_mul, transLog, ← add_zero (-(1-X^2) * _), ← zero_mul (kernel K p (p-1)),
    ← t,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  exact amRow (mem_Ico.mp hj).2

omit [CharP K p] in
lemma second (x : K) (k : ℕ) :
    derivative (X * derivative (C x * X^k)) = C (x * (k:K)^2) * X^(k-1) := by
  have t : X * derivative (C x * X^k) = C (x * k) * X^k := by
    cases k with
    | zero => simp
    | succ k => rw [derivative_C_mul,derivative_X_pow_succ,Nat.cast_succ,pow_succ,map_mul]; ring
  rw [t,derivative_C_mul,derivative_X_pow,map_mul,map_mul,map_pow]
  ring

lemma dcRow (hp : p%4=3) {j : ℕ} (hj : j < p) :
    (1-X^2) * derivative (X * derivative
      (∑ k ∈ Ico (j+1) p, C (oddFirst K j * oddGap K j k * wx K (j,k)) * X^k)) =
    2 * (C (oddFirst K j * (j:K)⁻¹) * (X^j-X^p)) := by
  calc
    _ = C (oddFirst K j * (j:K)⁻¹) * ((1-X^2) * ∑ k ∈ Ico (j+1) p,
            C (oddGap K j k) * X^(k-1)) := by
      simp only [derivative_sum,mul_sum,second]
      apply sum_congr rfl
      intro k hk
      obtain ⟨h,h'⟩ := mem_Ico.mp hk
      have nz : (k : K) ≠ 0 := castNZ (by omega) h'
      have e : oddFirst K j * oddGap K j k * wx K (j,k) * (k:K)^2 =
          (oddFirst K j * (j:K)⁻¹) * oddGap K j k := by
        simp only [wx]
        field_simp
      rw [e,map_mul]
      ring
    _ = _ := by
      rw [geometricX hj]
      by_cases q : j%2=1
      · rw [if_neg (by omega : j%2≠(p-1)%2)]; ring
      · simp [oddFirst,q]

/-- The selected B satisfies the second-order differential identity. -/
lemma dc (hp : p%4=3) :
    (1-X^2) * derivative (X * derivative (selected (triangle p) (wx K))) = 2 * Q K p := by
  rw [selected,sum_rows,derivative_sum,mul_sum,derivative_sum,mul_sum,Q,mul_sum]
  apply sum_congr rfl
  intro j hj
  exact dcRow hp (mem_Ico.mp hj).2

end Deriv

section Mixed
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The mixed-character relation, over any field containing a fourth root of unity. -/
theorem mixed_root (i : K) (hi : i^2 = -1) (hp : p%4=3)
    (h : ∑ j ∈ Ico 1 p, (j:K)⁻¹ = 0)
    (h0 : Z K p 2 0 + Z K p 2 2 = 0) (h1 : Z K p 2 1 + Z K p 2 3 = 0) :
    let A := colour (triangle p) (wx K)
    let B := colour (triangle p) (wy K)
    B 0 1 + B 2 1 + B 1 2 + B 3 2 + A 1 0 + A 3 0 - A 1 2 - A 3 2 = 0 := by
  have pos : ∀ jk ∈ triangle p, 0 < jk.2 := by
    intro jk hjk
    exact (mem_Ico.mp (mem_product.mp (mem_filter.mp hjk).1).2).1
  have lim : ∀ jk ∈ triangle p, jk.2 < p := by
    intro jk hjk
    exact (mem_Ico.mp (mem_product.mp (mem_filter.mp hjk).1).2).2
  apply cross _ _ _ i hi hp pos lim _ _ (am hp h0 h1) dn
  rw [logEq hp h]
  exact dc hp

/-- Evaluate over an algebraic closure and descend along its injective structure map. -/
theorem mixed (K : Type*) [Field K] [CharP K p] (hp : p%4=3)
    (reflect : ∀ a i : ℕ, 1 ≤ a → a ≤ 3 → i < 4 →
      Z K p a (3-i) = (-1)^a * Z K p a i)
    (total : Z K p 2 0 + Z K p 2 1 + Z K p 2 2 + Z K p 2 3 = 0) :
    let A := colour (triangle p) (wx K)
    let B := colour (triangle p) (wy K)
    B 0 1 + B 2 1 + B 1 2 + B 3 2 + A 1 0 + A 3 0 - A 1 2 - A 3 2 = 0 := by
  have h2 : (2:K) ≠ 0 := castNZ (p:=p) (k:=2) (by decide) (by omega)
  have r10 : Z K p 1 3 = -Z K p 1 0 := by
    simpa using reflect 1 0 (by decide) (by decide) (by decide)
  have r11 : Z K p 1 2 = -Z K p 1 1 := by
    simpa using reflect 1 1 (by decide) (by decide) (by decide)
  have r20 : Z K p 2 3 = Z K p 2 0 := by
    simpa using reflect 2 0 (by decide) (by decide) (by decide)
  have r21 : Z K p 2 2 = Z K p 2 1 := by
    simpa using reflect 2 1 (by decide) (by decide) (by decide)
  have h : ∑ j ∈ Ico 1 p, (j:K)⁻¹ = 0 := by
    calc
      _ = Z K p 1 0 + Z K p 1 1 + Z K p 1 2 + Z K p 1 3 := by
        simp only [Z,← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        have t : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
        rcases t with t|t|t|t <;> simp [t]
      _ = 0 := by rw [r10,r11]; ring
  have h0 : Z K p 2 0 + Z K p 2 2 = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination total + r21 - r20
  have h1 : Z K p 2 1 + Z K p 2 3 = 0 := by
    linear_combination total - h0
  let f := algebraMap K (AlgebraicClosure K)
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:AlgebraicClosure K) (show 0<2 by decide)
  have eh : ∑ j ∈ Ico 1 p, (j:AlgebraicClosure K)⁻¹ = 0 := by
    simpa using congrArg f h
  have eh0 : Z (AlgebraicClosure K) p 2 0 + Z (AlgebraicClosure K) p 2 2 = 0 := by
    simpa [Z,apply_ite f] using congrArg f h0
  have eh1 : Z (AlgebraicClosure K) p 2 1 + Z (AlgebraicClosure K) p 2 3 = 0 := by
    simpa [Z,apply_ite f] using congrArg f h1
  apply f.injective
  simpa [colour,slot,wx,wy,apply_ite f] using mixed_root i hi hp eh eh0 eh1

end Mixed

end Four.Weight

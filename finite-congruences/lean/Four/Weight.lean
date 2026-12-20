import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Algebraic certificates for the missing weight-three relation in Jha §10(3). -/
namespace Four.Weight
open Finset Polynomial

section Elimination
variable {K : Type*} [Field K]

set_option maxHeartbeats 1200000 in
/-- Elimination of level-four double sums. X and Y denote T₁₂ and T₂₁.
The last hypothesis is the unreflected relation at a fourth root of unity. -/
theorem elimination (X Y Z : ℕ → ℕ → K) (q : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h7 : (7 : K) ≠ 0)
    (reflect : ∀ a i : ℕ, 1 ≤ a → a ≤ 3 → i < 4 →
      Z a (3-i) = (-1)^a * Z a i)
    (halve : ∀ a : ℕ, 1 ≤ a → a ≤ 3 →
      Z a 0 + Z a 2 = 2^a * (Z a 0 + Z a 1))
    (even : Z 1 0 + Z 1 2 = -q)
    (total : Z 2 0 + Z 2 1 + Z 2 2 + Z 2 3 = 0)
    (yr : ∀ i j : ℕ, i < 4 → j < 4 → Y i j = -X (3-j) (3-i))
    (stuffle : ∀ i j : ℕ, i < 4 → j < 4 →
      X i j + Y j i = Z 1 i * Z 2 j - if i = j then Z 3 i else 0)
    (triangle : ∀ i j : ℕ, i < 4 → j < 4 →
      X i (3-j) = X i ((i+j)%4) + X j ((i+j)%4) + Y j ((i+j)%4))
    (distribution : X 0 0 + X 0 2 + X 2 0 + X 2 2 =
      8 * (X 0 0 + X 1 1 + Z 1 0 * Z 2 1))
    (cross : Y 0 1 + Y 2 1 + Y 1 2 + Y 3 2 + X 1 0 + X 3 0 - X 1 2 - X 3 2 = 0) :
    X 0 1 + X 0 0 / 3 = -3/4 * q * Z 2 1 + 11/7 * Z 3 1 := by
  have ref1 : Z 1 2 = -Z 1 1 := by simpa using reflect 1 1 (by decide) (by decide) (by decide)
  have z10 : 4 * Z 1 0 = -3*q := by
    linear_combination - (halve 1 (by decide) (by decide)) - 2 * ref1 + 3 * even
  have z22 : Z 2 2 = Z 2 1 := by simpa using reflect 2 1 (by decide) (by decide) (by decide)
  have z23 : Z 2 3 = Z 2 0 := by simpa using reflect 2 0 (by decide) (by decide) (by decide)
  have z20 : Z 2 0 = -Z 2 1 := by
    apply mul_left_cancel₀ h2
    linear_combination total - z22 - z23
  have z30 : 7 * Z 3 0 = -9 * Z 3 1 := by
    linear_combination -(halve 3 (by decide) (by decide)) +
      (reflect 3 1 (by decide) (by decide) (by decide))
  have s (i j : ℕ) (hi : i < 4) (hj : j < 4) := by
    have h := stuffle i j hi hj
    rw [yr j i hj hi] at h
    exact h
  have t (i j : ℕ) (hi : i < 4) (hj : j < 4) := by
    have h := triangle i j hi hj
    rw [yr j _ hj (Nat.mod_lt _ (by decide))] at h
    exact h
  have s00 := s 0 0 (by decide) (by decide)
  have s01 := s 0 1 (by decide) (by decide)
  have s02 := s 0 2 (by decide) (by decide)
  have s03 := s 0 3 (by decide) (by decide)
  have s10 := s 1 0 (by decide) (by decide)
  have s11 := s 1 1 (by decide) (by decide)
  have s12 := s 1 2 (by decide) (by decide)
  have s13 := s 1 3 (by decide) (by decide)
  have t00 := t 0 0 (by decide) (by decide)
  have t01 := t 0 1 (by decide) (by decide)
  have t10 := t 1 0 (by decide) (by decide)
  have t22 := t 2 2 (by decide) (by decide)
  have t31 := t 3 1 (by decide) (by decide)
  rw [yr 0 1 (by decide) (by decide), yr 2 1 (by decide) (by decide),
      yr 1 2 (by decide) (by decide), yr 3 2 (by decide) (by decide)] at cross
  norm_num [z22,z23,z20] at s00 s01 s02 s03 s10 s11 s12 s13 t00 t01 t10 t22 t31 cross
  have h : 2 * X 0 0 + 6 * X 0 1 = 6 * Z 1 0 * Z 2 1 - 5 * Z 3 0 + 3 * Z 3 1 := by
    linear_combination 5*s00 + 11*s01 + 3*s02 - 5*s03 + 6*s10 - 3*s11 + 2*s12 -
      7*s13 + 5*t00 - 2*t01 + 7*t10 + 3*t22 + 6*t31 - distribution + cross
  have h4 : (4:K) ≠ 0 := by rw [show (4:K)=2*2 by norm_num]; exact mul_ne_zero h2 h2
  field_simp
  linear_combination 14 * h + 21 * (Z 2 1) * z10 - 10 * z30

end Elimination

section Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Characteristic-p uniqueness requires two exceptional coefficients. -/
theorem constants (P : K[X]) (h : derivative P = 0) (hd : P.natDegree ≤ p) :
    P = C (eval 0 P) + C (P.coeff p) * X^p := by
  have hp := (Fact.out : p.Prime).pos
  ext n
  rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  by_cases hn : n = 0
  · subst n
    simp [Ne.symm hp.ne', coeff_zero_eq_eval_zero]
  rw [if_neg hn, zero_add]
  by_cases hnp : n = p
  · simp [hnp]
  rw [if_neg hnp, mul_zero]
  by_cases hlt : n < p
  · obtain _|m := n
    · contradiction
    have h' := congrArg (fun Q : K[X] => Q.coeff m) h
    simp only [coeff_derivative, coeff_zero] at h'
    have ne : ((m+1 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hlt
    rw [Nat.cast_succ] at ne
    exact (mul_eq_zero.mp h').resolve_right ne
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem euler_unique (P : K[X]) (hd : P.natDegree ≤ p)
    (h : derivative (X * derivative P) = 0) : derivative P = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hdeg : (X * derivative P).natDegree ≤ p := by
    exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_le) (natDegree_derivative_le _)).trans
      (by omega))
  have hz : (X * derivative P).coeff p = 0 := by
    cases p with
    | zero => contradiction
    | succ p =>
      rw [coeff_X_mul, coeff_derivative, ← Nat.cast_succ, CharP.cast_eq_zero K (p+1), mul_zero]
  have hx := constants _ h hdeg
  rw [hz] at hx
  simp only [eval_mul, eval_X, zero_mul, map_zero, add_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left X_ne_zero

/-- M is the cleared transform of A and N is the cleared transform of D.
L denotes the transformed logarithm Q(t) − t^p Q(1). -/
theorem mobius (M N B L : K[X]) (dm : M.natDegree ≤ p) (db : B.natDegree < p)
    (am : X * derivative M = -N)
    (dn : (1-X^2) * derivative N = -2 * L)
    (dc : (1-X^2) * derivative (X * derivative B) = 2 * L) :
    M = B + C (eval 0 M - eval 0 B) + C (M.coeff p) * X^p := by
  have hdeg : (M-B).natDegree ≤ p := (natDegree_sub_le _ _).trans (max_le dm db.le)
  have h : derivative (X * derivative (M-B)) = 0 := by
    have hne : (1-X^2 : K[X]) ≠ 0 := by
      intro e
      have h' := congrArg (eval (0:K)) e
      simp at h'
    apply mul_left_cancel₀ hne
    rw [map_sub, mul_sub, am, map_sub, map_neg, mul_sub, mul_neg, dn, dc]
    ring
  have c := constants _ (euler_unique _ hdeg h) hdeg
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt db, sub_zero, eval_sub] at c
  linear_combination c

end Polynomial

section Roots
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The polynomial obtained by clearing (1+t)^p after the involution. -/
noncomputable def kernel (K : Type*) [Field K] (p k : ℕ) : K[X] := (1-X)^k*(1+X)^(p-k)

def oddGap (K : Type*) [Field K] (j k : ℕ) : K :=
  if j%2 = k%2 then 0 else 2

def oddFirst (K : Type*) [Field K] (j : ℕ) : K :=
  if j%2 = 1 then 2 else 0

/-- Filter on the two residue classes. -/
def slot (j k a b : ℕ) (x : K) := if j%4 = a ∧ k%4 = b then x else 0

private theorem fourth (i : K) (h : i^2 = -1) (k : ℕ) :
    i^k = i^(k%4) := by
  have h4 : i^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, h]; ring
  conv =>
    lhs
    rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h4, one_pow, mul_one]

private theorem ker_eval (i : K) (hi : i^2 = -1) (hp : p%4=3)
    {k : ℕ} (hk : k ≤ p) :
    eval i (kernel K p k) = (-i)^k * (1-i) := by
  unfold kernel
  rw [eval_mul, eval_pow, eval_pow, eval_sub, eval_add, eval_one, eval_X,
    show 1-i = (-i)*(1+i) by linear_combination hi, mul_pow, mul_assoc, ← pow_add,
    Nat.add_sub_of_le hk, add_pow_char, one_pow, fourth i hi p, hp, pow_succ, hi]
  ring_nf; rw [hi]; ring

set_option maxHeartbeats 1500000 in
private theorem pointwise (i : K) (hi : i^2 = -1) (hp : p%4=3)
    (j k : ℕ) (hk : k ≤ p) (x y : K) :
    oddGap K j k * y * (eval i (kernel K p k) + eval (-i) (kernel K p k) - 2)
      - oddFirst K j * oddGap K j k * x * (i^k + (-i)^k) =
    -8 * (slot j k 0 1 y + slot j k 2 1 y + slot j k 1 2 y + slot j k 3 2 y +
      slot j k 1 0 x + slot j k 3 0 x - slot j k 1 2 x - slot j k 3 2 x) := by
  have hni : (-i)^2 = -1 := by rw [neg_sq, hi]
  rw [ker_eval i hi hp hk,ker_eval (-i) hni hp hk, neg_neg, fourth i hi k,
    fourth (-i) hni k]
  have h3 : i^3 = -i := by rw [pow_succ, hi]; ring
  have h3' : (-i)^3 = i := by rw [pow_succ, hni]; ring
  have hj' : j%2 = (j%4)%2 := by omega
  have hk' : k%2 = (k%4)%2 := by omega
  have bounds (a : ℕ) : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases bounds j with hj|hj|hj|hj <;> rcases bounds k with hk''|hk''|hk''|hk'' <;>
    simp only [oddGap, oddFirst, slot, hj', hk', hj, hk'', hi, hni, h3, h3'] <;>
    norm_num <;> ring_nf <;> simp [hi] <;> ring


/-- Weighted sums over any finite subset of the triangle. -/
def colour (s : Finset (ℕ × ℕ)) (v : ℕ × ℕ → K) (a b : ℕ) :=
  ∑ jk ∈ s, slot jk.1 jk.2 a b (v jk)

noncomputable def transformed (p : ℕ) (s : Finset (ℕ × ℕ)) (y : ℕ × ℕ → K) : K[X] :=
  ∑ jk ∈ s, C (oddGap K jk.1 jk.2 * y jk) * kernel K p jk.2

noncomputable def selected (s : Finset (ℕ × ℕ)) (x : ℕ × ℕ → K) : K[X] :=
  ∑ jk ∈ s, C (oddFirst K jk.1 * oddGap K jk.1 jk.2 * x jk) * X^jk.2

omit [Fact p.Prime] [CharP K p] in
private theorem average (M B : K[X]) (i : K) (hi : i^2 = -1) (hp : p%4=3)
    (h : M = B + C (eval 0 M - eval 0 B) + C (M.coeff p) * X^p)
    (b0 : eval 0 B = 0) :
    eval i M + eval (-i) M - 2 * eval 0 M - (eval i B + eval (-i) B) = 0 := by
  have e (j : K) : eval j M = eval j B + eval 0 M + M.coeff p * j^p := by
    have t := congrArg (eval j) h
    simpa [b0] using t
  rw [e i, e (-i), fourth i hi p, fourth (-i) (by rw [neg_sq,hi]) p, hp]
  ring

private theorem average_sum (s : Finset (ℕ × ℕ)) (x y : ℕ × ℕ → K) (i : K)
    (hi : i^2 = -1) (hp : p%4=3) (lim : ∀ jk ∈ s, jk.2 < p) :
    eval i (transformed p s y) + eval (-i) (transformed p s y) -
      2 * eval 0 (transformed p s y) - (eval i (selected s x) + eval (-i) (selected s x)) =
    -8 * (colour s y 0 1 + colour s y 2 1 + colour s y 1 2 + colour s y 3 2 +
      colour s x 1 0 + colour s x 3 0 - colour s x 1 2 - colour s x 3 2) := by
  simp only [transformed, selected, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X,
    colour, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro jk hjk
  have z : eval 0 (kernel K p jk.2) = 1 := by simp [kernel]
  rw [z]
  linear_combination pointwise i hi hp jk.1 jk.2 (lim jk hjk).le (x jk) (y jk)

omit [Fact p.Prime] [CharP K p] in
private theorem degM (s : Finset (ℕ × ℕ)) (y : ℕ × ℕ → K)
    (lim : ∀ jk ∈ s, jk.2 < p) : (transformed p s y).natDegree ≤ p := by
  apply natDegree_sum_le_of_forall_le
  intro jk hjk
  have h₁ : (1-X : K[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have h₂ : (1+X : K[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  unfold kernel
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add]
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h₁))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h₂))).trans (by
      have := lim jk hjk
      simp only [mul_one]
      omega))

omit [CharP K p] in
private theorem degB (s : Finset (ℕ × ℕ)) (x : ℕ × ℕ → K)
    (lim : ∀ jk ∈ s, jk.2 < p) : (selected s x).natDegree < p := by
  have hp := (Fact.out : p.Prime).pos
  apply Nat.lt_of_le_of_lt _ (show p-1 < p by omega)
  apply natDegree_sum_le_of_forall_le
  intro jk hjk
  apply natDegree_mul_le.trans
  rw [natDegree_C, natDegree_X_pow]
  have := lim jk hjk
  omega


/-- From the three polynomial derivative identities to the extra double-sum relation.
Here x and y are the weights 1/(jk²) and 1/(j²k) on the triangle. -/
theorem cross (s : Finset (ℕ × ℕ)) (x y : ℕ × ℕ → K) (i : K)
    (hi : i^2 = -1) (hp : p%4=3) (pos : ∀ jk ∈ s, 0 < jk.2)
    (lim : ∀ jk ∈ s, jk.2 < p) (N L : K[X])
    (am : X * derivative (transformed p s y) = -N)
    (dn : (1-X^2) * derivative N = -2 * L)
    (dc : (1-X^2) * derivative (X * derivative (selected s x)) = 2 * L) :
    colour s y 0 1 + colour s y 2 1 + colour s y 1 2 + colour s y 3 2 +
      colour s x 1 0 + colour s x 3 0 - colour s x 1 2 - colour s x 3 2 = 0 := by
  have b0 : eval 0 (selected s x) = 0 := by
    unfold selected
    rw [eval_finset_sum]
    apply sum_eq_zero
    intro jk hjk
    simp [zero_pow (pos jk hjk).ne']
  have h := average _ _ i hi hp (mobius _ N _ L (degM s y lim) (degB s x lim) am dn dc) b0
  rw [average_sum s x y i hi hp lim] at h
  have h2 : (2 : K) ≠ 0 := by
    change ((2:ℕ) : K) ≠ 0
    rw [Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h8 : (8:K) ≠ 0 := by rw [show (8:K) = 2^3 by norm_num]; exact pow_ne_zero _ h2
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr h8)

end Roots
end Four.Weight

namespace Four.Weight
open Finset

def triangle (p : ℕ) := ((Ico 1 p) ×ˢ (Ico 1 p)).filter (fun jk => jk.1 < jk.2)

def wx (K : Type*) [Field K] (jk : ℕ × ℕ) : K := (jk.1 : K)⁻¹ * (jk.2 : K)⁻¹ ^ 2

def wy (K : Type*) [Field K] (jk : ℕ × ℕ) : K := (jk.1 : K)⁻¹ ^ 2 * (jk.2 : K)⁻¹

def Z (K : Type*) [Field K] (p r a : ℕ) :=
  ∑ j ∈ Ico 1 p, if j%4 = a then (j:K)⁻¹ ^ r else 0

end Four.Weight

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A terminating form of Gasper's summation

We evaluate the top coefficient of the Lagrange interpolant at the nodes
Q^(-k) + A Q^k. The nodal differences give the two main shifted products.
Each remaining pair comes from a polynomial of degree h. The total degree
is less than M, so the interpolation coefficient vanishes.

Theorem gasper is the general finite summation. Theorem two_shifts gives
the two specializations used for Guo–Schlosser with d = 2m+5, L = 2l+1,
x = q^n, E = x^(2−d), and w = q^((d−r)/2). The required field identities,
distinctness of the nodes, and nonzero denominators are explicit hypotheses.
Theorem terminating transports the two equations to a subring via an
injective map, for use with the local expansions in Four.Reflection.
-/

namespace Four.Terminate
noncomputable section
open Finset Polynomial Lagrange
variable {K : Type*} [Field K] {Q A : K} {M : ℕ}

theorem interpolation {z : ℕ → K} {f : K[X]} (hz : Set.InjOn z (range (M+1)))
    (hf : f.natDegree < M) :
    ∑ k ∈ range (M+1), nodalWeight (range (M+1)) z k * f.eval (z k) = 0 := by
  have hd : f.degree < ↑(range (M+1)).card := by
    rw [card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (Nat.lt_succ_of_lt hf))
  have e := congrArg (fun P : K[X] => P.coeff M) (eq_interpolate hz hd)
  dsimp only at e
  rw [coeff_eq_zero_of_natDegree_lt hf, interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C,
    finset_sum_coeff] at e
  refine Eq.trans ?_ e.symm
  refine sum_congr rfl (fun k hk => ?_)
  have he := (nodal_monic (s := (range (M+1)).erase k) (v := z)).coeff_natDegree
  rw [natDegree_nodal, card_erase_of_mem hk, card_range, Nat.add_sub_cancel] at he
  rw [coeff_mul_C, coeff_C_mul, ← nodal_erase_eq_nodal_div hk, he, mul_one]

def P (Q b : K) (t : ℕ) := ∏ j ∈ range t, (1-b*Q^j)

lemma P_add (Q b : K) (t u : ℕ) : P Q b (t+u) = P Q b t * P Q (b*Q^t) u := by
  simp only [P, prod_range_add, pow_add, mul_assoc]

lemma shift (Q b : K) (t u : ℕ) :
    P Q (b*Q^t) u * P Q b t = P Q b u * P Q (b*Q^u) t := by
  rw [mul_comm, ← P_add, add_comm, P_add]

def node (Q A : K) (k : ℕ) := (Q^k)⁻¹ + A*Q^k
def Δ (Q A : K) (M k : ℕ) :=
  ∏ j ∈ (range (M+1)).erase k, (node Q A k - node Q A j)
def gap (Q : K) (k j : ℕ) := if j = k then 1 else 1-(Q^j)⁻¹*Q^k
def G (Q : K) (M k : ℕ) := ∏ j ∈ range (M+1), gap Q k j

lemma gap_shift (hQ : Q ≠ 0) (k j : ℕ) : gap Q (k+1) (j+1) = gap Q k j := by
  by_cases hj : j = k
  · simp [gap,hj]
  simp only [gap, Nat.succ.injEq, if_neg hj, pow_succ]
  field_simp

lemma G_step (hQ : Q ≠ 0) {k : ℕ} (hk : k < M) :
    G Q M (k+1) * (1-(Q^M)⁻¹*Q^k) = G Q M k * (1-Q*Q^k) := by
  unfold G
  rw [prod_range_succ',prod_range_succ]
  simp_rw [gap_shift hQ]
  have he : gap Q k M = 1-(Q^M)⁻¹*Q^k := if_neg hk.ne'
  have hf : gap Q (k+1) 0 = 1-Q*Q^k := by simp [gap, pow_succ']
  rw [he,hf,mul_right_comm]

/-- The moving gap product accounts for the terminating parameter. -/
lemma G_mul (hQ : Q ≠ 0) (k : ℕ) (hk : k ≤ M) :
    G Q M k * P Q (Q^M)⁻¹ k = G Q M 0 * P Q Q k := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    have hs (b : K) : P Q b (k+1) = P Q b k * (1-b*Q^k) := prod_range_succ _ _
    rw [hs, hs Q, ← mul_assoc, mul_right_comm, G_step hQ (by omega : k<M),
      mul_right_comm, ih (by omega), mul_assoc]

/-- Factoring the differences of two nodes. -/
lemma delta_eq (hQ : Q ≠ 0) (A : K) (k : ℕ) (hk : k ≤ M) :
    Δ Q A M k * (1-A*Q^(2*k)) = ((Q^k)⁻¹)^M * G Q M k * P Q (A*Q^k) (M+1) := by
  have hi : k ∈ range (M+1) := mem_range.mpr (by omega)
  have he : Δ Q A M k = ∏ j ∈ (range (M+1)).erase k,
      ((Q^k)⁻¹ * gap Q k j * (1-A*Q^k*Q^j)) := by
    refine prod_congr rfl (fun j hj => ?_)
    rw [node, node, gap, if_neg (mem_erase.mp hj).1]
    field_simp
    ring
  rw [he,prod_mul_distrib,prod_mul_distrib,prod_const,card_erase_of_mem hi,card_range,
    Nat.add_sub_cancel, prod_erase _ (show gap Q k k = 1 by simp [gap]), mul_assoc]
  unfold G P
  rw [← prod_erase_mul _ (fun j => 1-A*Q^k*Q^j) hi, two_mul, pow_add, mul_assoc A]

def mainTerm (Q A : K) (M k : ℕ) :=
  (1-A*Q^(2*k)) * (Q^k)^M *
    ((P Q (Q^M)⁻¹ k * P Q A k) / (P Q Q k * P Q (A*Q^(M+1)) k))

lemma delta_term (hQ : Q ≠ 0) (k : ℕ) (hk : k ≤ M)
    (hd : P Q Q k * P Q (A*Q^(M+1)) k ≠ 0) :
    Δ Q A M k * mainTerm Q A M k = G Q M 0 * P Q A (M+1) := by
  rw [mainTerm, ← mul_assoc, ← mul_assoc, delta_eq hQ A k hk, ← mul_div_assoc]
  apply (div_eq_iff hd).mpr
  calc
    _ = (((Q^k)⁻¹)^M * (Q^k)^M) * (G Q M k * P Q (Q^M)⁻¹ k) *
          (P Q (A*Q^k) (M+1) * P Q A k) := by ring
    _ = _ := by
      rw [← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hQ), one_pow, one_mul,
        G_mul hQ k hk, shift]
      ring

def pairPoly (Q b c : K) (h : ℕ) : K[X] :=
  ∏ j ∈ range h, (X - C (b*Q^j + c*Q^(h-1-j)))

lemma pair_eval (hQ : Q ≠ 0) {b c : K} {h : ℕ} (hp : b*c*Q^h = A*Q) (k : ℕ) :
    (pairPoly Q b c h).eval (node Q A k) =
      ((Q^k)⁻¹)^h * P Q (b*Q^k) h * P Q (c*Q^k) h := by
  unfold pairPoly P
  rw [eval_prod]
  conv_rhs =>
    rhs
    rw [← prod_range_reflect (fun j => 1-c*Q^k*Q^j) h]
  conv_rhs =>
    lhs; lhs
    rw [← card_range h, ← prod_const]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl (fun j hj => ?_)
  have hj' := mem_range.mp hj
  have ha : b*Q^j*(c*Q^(h-1-j)) = A := by
    apply mul_right_cancel₀ hQ
    rw [← hp, mul_mul_mul_comm, mul_assoc, ← pow_add, ← pow_succ, show j+(h-1-j)+1=h by omega]
  rw [eval_sub, eval_C, eval_X, node, ← ha]
  field_simp
  ring

def pairTerm (Q b c : K) (h k : ℕ) :=
  ((Q^k)⁻¹)^h * ((P Q (b*Q^h) k * P Q (c*Q^h) k) / (P Q b k * P Q c k))

lemma pair_term (hQ : Q ≠ 0) {b c : K} {h : ℕ} (hp : b*c*Q^h = A*Q)
    (k : ℕ) (hd : P Q b k * P Q c k ≠ 0) :
    P Q b h * P Q c h * pairTerm Q b c h k = (pairPoly Q b c h).eval (node Q A k) := by
  rw [pairTerm, ← mul_assoc, ← mul_div_assoc, pair_eval hQ hp]
  apply (div_eq_iff hd).mpr
  calc
    _ = ((Q^k)⁻¹)^h * (P Q (b*Q^h) k * P Q b h) * (P Q (c*Q^h) k * P Q c h) := by ring
    _ = _ := by rw [shift, shift Q c]; ring

variable {s : Finset ℕ} {b c : ℕ → K} {h : ℕ → ℕ}

def allPoly (Q : K) (s : Finset ℕ) (b c : ℕ → K) (h : ℕ → ℕ) :=
  ∏ i ∈ s, pairPoly Q (b i) (c i) (h i)

lemma all_low (Q : K) (s : Finset ℕ) (b c : ℕ → K) (h : ℕ → ℕ) :
    (allPoly Q s b c h).natDegree ≤ ∑ i ∈ s, h i := by
  refine le_trans (natDegree_prod_le _ _) (sum_le_sum (fun i _ => ?_))
  unfold pairPoly
  refine le_trans (natDegree_prod_le _ _) ?_
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one, le_refl]

structure Valid (Q A : K) (M : ℕ) (s : Finset ℕ) (b c : ℕ → K) (h : ℕ → ℕ) : Prop where
  ne : Q ≠ 0
  distinct : Set.InjOn (node Q A) (range (M+1))
  low : ∑ i ∈ s, h i < M
  prod : ∀ i ∈ s, b i * c i * Q^(h i) = A*Q
  denom : ∀ k ≤ M, P Q Q k * P Q (A*Q^(M+1)) k ≠ 0
  pair : ∀ i ∈ s, ∀ k ≤ M, P Q (b i) k * P Q (c i) k ≠ 0

/-- The terminating Gasper sum, with the two denominator parameters b and c
for each pair, and corresponding numerators b Q^h and c Q^h. -/
theorem gasper (v : Valid Q A M s b c h) :
    ∑ k ∈ range (M+1), mainTerm Q A M k *
      ∏ i ∈ s, pairTerm Q (b i) (c i) (h i) k = 0 := by
  have H := interpolation v.distinct (lt_of_le_of_lt (all_low Q s b c h) v.low)
  let C₀ := G Q M 0 * P Q A (M+1)
  let D₀ := ∏ i ∈ s, (P Q (b i) (h i) * P Q (c i) (h i))
  have hD : D₀ ≠ 0 := by
    refine prod_ne_zero_iff.mpr (fun i hi => v.pair i hi _ ?_)
    exact le_trans (single_le_sum (f := h) (fun _ _ => Nat.zero_le _) hi) v.low.le
  apply mul_left_cancel₀ hD
  rw [mul_zero,mul_sum]
  have e := congrArg (C₀ * ·) H
  dsimp only at e
  rw [mul_zero,mul_sum] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl (fun k hk => ?_)
  have hle := Nat.le_of_lt_succ (mem_range.mp hk)
  have hm : mainTerm Q A M k = C₀ * nodalWeight (range (M+1)) (node Q A) k := by
    have hw := nodalWeight_ne_zero v.distinct hk
    rw [nodalWeight_eq_eval_nodal_erase_inv,eval_nodal] at hw ⊢
    change (Δ Q A M k)⁻¹ ≠ 0 at hw
    change _ = C₀ * (Δ Q A M k)⁻¹
    have he : Δ Q A M k * mainTerm Q A M k = C₀ := delta_term v.ne k hle (v.denom k hle)
    rw [← he, mul_comm (Δ Q A M k), mul_assoc, mul_inv_cancel₀ (by intro e; rw [e, inv_zero] at hw; exact hw rfl), mul_one]
  rw [mul_left_comm, hm, mul_assoc]
  unfold allPoly D₀
  rw [← prod_mul_distrib, eval_prod]
  congr 2
  exact prod_congr rfl (fun i hi => pair_term v.ne (v.prod i hi) k (v.pair i hi k hle))


/-- A single shift by t (in the application t = q^(n λ)). -/
def ratio (Q A t : K) (k : ℕ) := P Q (A*t) k / P Q (Q/t) k

lemma main_eq {E : K} (hQ : Q ≠ 0) (he : A*E = (Q^M)⁻¹) (k : ℕ) :
    mainTerm Q A M k =
      (1-A*Q^(2*k)) * (Q^k)^M * (ratio Q A 1 k * ratio Q A E k) := by
  have hz : A*E ≠ 0 := he ▸ inv_ne_zero (pow_ne_zero _ hQ)
  have hb : Q/E = A*Q^(M+1) := by
    apply (div_eq_iff (right_ne_zero_of_mul hz)).mpr
    rw [pow_succ]
    calc
      _ = (A*E)*Q^M*Q := by rw [he, inv_mul_cancel₀ (pow_ne_zero _ hQ), one_mul]
      _ = _ := by ring
  rw [mainTerm, ratio, ratio, mul_one, div_one, he, hb, div_mul_div_comm,
    mul_comm (P Q A k)]

lemma pair_eq {y z : K} {t : ℕ} (hQ : Q ≠ 0) (hy : A*y*z = Q^(t+1)) (k : ℕ) :
    pairTerm Q (Q/y) (Q/z) t k =
      ((Q^k)⁻¹)^t * (ratio Q A y k * ratio Q A z k) := by
  have hz : A*y*z ≠ 0 := by rw [hy]; exact pow_ne_zero _ hQ
  have hu : (Q/y)*Q^t = A*z := by
    rw [div_mul_eq_mul_div, (div_eq_iff (right_ne_zero_of_mul (left_ne_zero_of_mul hz)))]
    rw [← pow_succ', ← hy, mul_right_comm]
  have hv : (Q/z)*Q^t = A*y := by
    rw [div_mul_eq_mul_div, (div_eq_iff (right_ne_zero_of_mul hz)), ← pow_succ', hy]
  rw [pairTerm, hu, hv, ratio, ratio, div_mul_div_comm, mul_comm (P Q (A*z) k)]

def shiftedTerm (Q A E : K) (D : ℕ) (s : Finset ℕ) (y z : ℕ → K) (k : ℕ) :=
  (1-A*Q^(2*k)) * Q^(D*k) * (ratio Q A 1 k * ratio Q A E k) *
    ∏ i ∈ s, (ratio Q A (y i) k * ratio Q A (z i) k)

variable {D : ℕ} {E : K} {y z : ℕ → K}

theorem shifted (v : Valid Q A M s (fun i => Q/y i) (fun i => Q/z i) h)
    (he : A*E = (Q^M)⁻¹) (hy : ∀ i ∈ s, A*y i*z i = Q^(h i+1))
    (hD : M = D + ∑ i ∈ s, h i) :
    ∑ k ∈ range (M+1), shiftedTerm Q A E D s y z k = 0 := by
  refine Eq.trans ?_ (gasper v)
  refine sum_congr rfl (fun k _ => ?_)
  have hp : ∏ i ∈ s, pairTerm Q (Q/y i) (Q/z i) (h i) k =
      ∏ i ∈ s, (((Q^k)⁻¹)^(h i) * (ratio Q A (y i) k * ratio Q A (z i) k)) :=
    prod_congr rfl (fun i hi => pair_eq v.ne (hy i hi) k)
  have hx : (Q^k)^M * ((Q^k)⁻¹)^(∑ i ∈ s, h i) = Q^(D*k) := by
    rw [hD, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ v.ne),
      one_pow, mul_one, ← pow_mul, mul_comm k]
  rw [hp, prod_mul_distrib, Finset.prod_pow_eq_pow_sum, main_eq v.ne he, shiftedTerm, ← hx]
  ring

/-- For d = 2m+5, the m+2 pairs consist of the first variable pair, m
identical pairs and one final pair with a cancelling parameter w. -/
def Y (x : K) (u i : ℕ) := if i=0 then x*x^u else x
def Z (x w : K) (m u i : ℕ) := if i=0 then x/x^u else if i=m+1 then w else x

/-- The shifts 1, E, x^(1+u), x^(1−u), and 2m+1 more copies of x,
written multiplicatively. Here x = q^n, E = x^(2-d). -/
def specialized (Q A E x : K) (D m u k : ℕ) :=
  (1-A*Q^(2*k)) * Q^(D*k) * (ratio Q A 1 k * ratio Q A E k) *
    (ratio Q A (x*x^u) k * ratio Q A (x/x^u) k * (ratio Q A x k)^(2*m+1))

variable {x w : K} {m u : ℕ}

lemma collapse (hw : A*w = Q/w) (k : ℕ) (hd : P Q (Q/w) k ≠ 0) :
    shiftedTerm Q A E D (range (m+2)) (Y x u) (Z x w m u) k =
      specialized Q A E x D m u k := by
  have hc : ratio Q A w k = 1 := by
    rw [ratio, hw, div_self hd]
  unfold shiftedTerm specialized
  congr 1
  rw [prod_range_succ, prod_range_succ']
  have hmid : (∏ i ∈ range m, ratio Q A (Y x u (i+1)) k *
      ratio Q A (Z x w m u (i+1)) k) = (ratio Q A x k * ratio Q A x k)^m := by
    rw [← card_range m, ← prod_const]
    simp only [card_range]
    refine prod_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    simp [Y,Z,hi'.ne]
  rw [hmid, pow_succ, pow_mul, sq]
  simp only [Y,Z,Nat.succ_ne_zero,if_false,if_true,hc]
  ring

theorem specialized_zero (v : Valid Q A M (range (m+2))
      (fun i => Q/Y x u i) (fun i => Q/Z x w m u i) h)
    (he : A*E = (Q^M)⁻¹)
    (hy : ∀ i ∈ range (m+2), A*Y x u i*Z x w m u i = Q^(h i+1))
    (hD : M = D + ∑ i ∈ range (m+2), h i) (hw : A*w = Q/w) :
    ∑ k ∈ range (M+1), specialized Q A E x D m u k = 0 := by
  refine Eq.trans ?_ (shifted v he hy hD)
  refine sum_congr rfl (fun k hk => ?_)
  have hd := right_ne_zero_of_mul (v.pair (m+1) (mem_range.mpr (by omega)) k
    (Nat.le_of_lt_succ (mem_range.mp hk)))
  simp only [Z, Nat.succ_ne_zero,if_false,if_true] at hd
  exact (collapse hw k hd).symm

/-- Transfer both terminating identities into the ring of the local jets.
The map can be the inclusion of that ring into its field of fractions. -/
theorem terminating {R : Type*} [CommRing R] (ι : R →+* K) (hinj : Function.Injective ι)
    (T : ℕ → ℕ → R) (c₀ : K)
    (v : ∀ u ≤ 1, Valid Q A M (range (m+2))
      (fun i => Q/Y x u i) (fun i => Q/Z x w m u i) h)
    (he : A*E = (Q^M)⁻¹)
    (hy : ∀ u ≤ 1, ∀ i ∈ range (m+2), A*Y x u i*Z x w m u i = Q^(h i+1))
    (hD : M = D + ∑ i ∈ range (m+2), h i) (hw : A*w = Q/w)
    (ht : ∀ u ≤ 1, ∀ k ≤ M, ι (T u k) = c₀ * specialized Q A E x D m u k) :
    ∀ u ≤ 1, ∑ k ∈ range (M+1), T u k = 0 := by
  intro u hu
  apply hinj
  rw [_root_.map_sum, _root_.map_zero]
  have hh := congrArg (c₀ * ·) (specialized_zero (v u hu) he (hy u hu) hD hw)
  dsimp only at hh
  rw [mul_sum,mul_zero] at hh
  exact Eq.trans (sum_congr rfl (fun k hk => ht u hu k (Nat.le_of_lt_succ (mem_range.mp hk)))) hh


/-- With L = 2l+1 the heights are L−1, except for the last pair of height l. -/
def heights (m l i : ℕ) := if i=m+1 then l else 2*l

lemma heights_sum (m l : ℕ) : ∑ i ∈ range (m+2), heights m l i = (2*m+3)*l := by
  rw [sum_range_succ]
  have h : ∑ i ∈ range (m+1), heights m l i = ∑ _i ∈ range (m+1), 2*l :=
    sum_congr rfl (fun i hi => if_neg (mem_range.mp hi).ne)
  rw [h,sum_const,card_range,smul_eq_mul,heights,if_pos rfl]
  ring

lemma balance {l : ℕ} (hQ : Q ≠ 0) (hx : A*x*x = Q^(2*l+1))
    (hw : A*x*w = Q^(l+1)) (m u i : ℕ) :
    A*Y x u i*Z x w m u i = Q^(heights m l i+1) := by
  by_cases hi : i=0
  · subst i
    have h : A*x*x ≠ 0 := by rw [hx]; exact pow_ne_zero _ hQ
    have hn := right_ne_zero_of_mul h
    simp only [Y,Z,heights,if_true,Nat.zero_ne_add_one,if_false,← hx]
    field_simp
  by_cases hm : i=m+1
  · simp [Y,Z,heights,hm,hw]
  simp [Y,Z,heights,hi,hm,hx]

lemma dual {y z : K} {t : ℕ} (hQ : Q ≠ 0) (hy : A*y*z = Q^(t+1)) :
    Q/y * (Q/z) * Q^t = A*Q := by
  have hn : A*y*z ≠ 0 := by rw [hy]; exact pow_ne_zero _ hQ
  have h1 := right_ne_zero_of_mul hn
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  rw [div_mul_div_comm,div_mul_eq_mul_div,div_eq_iff (mul_ne_zero h2 h1)]
  calc
    _ = Q * Q^(t+1) := by rw [pow_succ',mul_assoc]
    _ = _ := by rw [← hy]; ring

/-- The two terminating identities in the field K, with the actual heights.
The nonvanishing assumptions are just the denominators and distinct nodes. -/
theorem two_shifts {l : ℕ} (hQ : Q ≠ 0) (hz : Set.InjOn (node Q A) (range (M+1)))
    (hD : M = D + (2*m+3)*l) (hd : 0 < D)
    (he : A*E = (Q^M)⁻¹) (hx : A*x*x = Q^(2*l+1)) (hw : A*x*w = Q^(l+1))
    (hc : A*w = Q/w)
    (h₀ : ∀ k ≤ M, P Q Q k * P Q (A*Q^(M+1)) k ≠ 0)
    (h₁ : ∀ u ≤ 1, ∀ i ∈ range (m+2), ∀ k ≤ M,
      P Q (Q/Y x u i) k * P Q (Q/Z x w m u i) k ≠ 0) :
    ∀ u ≤ 1, ∑ k ∈ range (M+1), specialized Q A E x D m u k = 0 := by
  intro u hu
  have hy := balance hQ hx hw m u
  refine specialized_zero (h := heights m l) ?_ he (fun i _ => hy i)
    (by rw [heights_sum,hD]) hc
  exact ⟨hQ, hz, by rw [heights_sum]; omega, fun i _ => dual hQ (hy i), h₀, h₁ u hu⟩

end
end Four.Terminate

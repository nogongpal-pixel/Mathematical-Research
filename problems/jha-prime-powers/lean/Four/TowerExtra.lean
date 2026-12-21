import Four.Tower
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Totient

/-! Explicit factorial kernels for the three finite identities. -/
namespace Four.Tower
open Finset
noncomputable section

/-- The rising factorial (1/2)_{n-1}, with its value at n=0. -/
def prevHalf : ℕ → ℚ
  | 0 => -2
  | n+1 => ((n:ℚ)-h)*prevHalf n

def halfPoch (n : ℕ) := ((n:ℚ)-h)*prevHalf n
def invHalf (n : ℕ) := (halfPoch n)⁻¹
def invFac (n : ℕ) : ℚ := (n.factorial:ℚ)⁻¹
def a (n : ℕ) := halfPoch n * invFac n
def scale (d : ℚ) (n : ℕ) := a n ^ 3 * d^n

def L₀ (n k : ℕ) : ℚ :=
  if k ≤ n then
    (-1:ℚ)^(n+k) * scale (1/4) n * prevHalf (n+k) * halfPoch (n-k) *
      invFac (n-k)^2 * invHalf k^2
  else 0

def K₀ (n k : ℕ) : ℚ :=
  if k ≤ n then
    scale (1/64) n * prevHalf (2*n+k) * invFac (n-k)^2 * invHalf k^3
  else 0

/-- The entry K_n(-i) on 0 ≤ i ≤ n. -/
def D₀ (n i : ℕ) : ℚ :=
  (-1:ℚ)^i * scale (1/64) n * prevHalf (2*n-i) * invFac (n+i)^2 * halfPoch i^3

@[simp] lemma half_zero : halfPoch 0 = 1 := by norm_num [halfPoch, prevHalf, h]
@[simp] lemma invHalf_zero : invHalf 0 = 1 := by simp [invHalf]
@[simp] lemma invFac_zero : invFac 0 = 1 := by simp [invFac]

lemma half_step (n : ℕ) : halfPoch (n+1) = ((n:ℚ)+h)*halfPoch n := by
  unfold halfPoch
  rw [prevHalf, Nat.cast_add, Nat.cast_one]
  unfold h
  ring

lemma invHalf_step (n : ℕ) : ((n:ℚ)+h)*invHalf (n+1) = invHalf n := by
  have hn : 0 < (n:ℚ)+h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num [h])
  rw [invHalf, half_step, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, invHalf]

lemma invFac_step (n : ℕ) : ((n:ℚ)+1)*invFac (n+1) = invFac n := by
  have hn : 0 < (n:ℚ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  rw [invFac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, invFac]

lemma scale_step (d : ℚ) (n : ℕ) :
    ((n:ℚ)+1)^3 * scale d (n+1) = ((n:ℚ)+h)^3 * d * scale d n := by
  unfold scale a
  rw [half_step, ← invFac_step n, pow_succ d n]
  ring

private lemma fact_unit (n : ℕ) : (n.factorial:ℚ) * invFac n = 1 := by
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem duplicate (n : ℕ) :
    ((2*n).factorial:ℚ) = 4^n * (n.factorial:ℚ) * halfPoch n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ (2*n), Nat.factorial_succ n,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ih, half_step, pow_succ]
    push_cast
    unfold h
    ring

private lemma choose_fact (n : ℕ) : bin n * (n.factorial:ℚ)^2 = ((2*n).factorial:ℚ) := by
  rw [bin, two_mul, sq, ← mul_assoc]
  exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n n

private lemma choose_inv (n : ℕ) : bin n * invFac (2*n) = invFac n ^2 := by
  have e := congrArg (fun q : ℚ => q * invFac n^2 * invFac (2*n)) (choose_fact n)
  change bin n * (n.factorial:ℚ)^2 * invFac n^2 * invFac (2*n) =
    ((2*n).factorial:ℚ) * invFac n^2 * invFac (2*n) at e
  rw [mul_assoc (bin n), ← mul_pow, fact_unit, one_pow, mul_one,
    mul_right_comm ((2*n).factorial:ℚ), fact_unit, one_mul] at e
  exact e

private lemma inv_dup (n : ℕ) :
    halfPoch n * invFac (2*n) = invFac n * (1/4:ℚ)^n := by
  have he := fact_unit (2*n)
  rw [duplicate] at he
  calc
    _ = (4^n * (n.factorial:ℚ) * halfPoch n * invFac (2*n)) *
        (invFac n * (1/4:ℚ)^n) := by
      rw [show (4:ℚ)^n * (n.factorial:ℚ) * halfPoch n * invFac (2*n) *
            (invFac n * (1/4:ℚ)^n) =
          (n.factorial * invFac n) * (4*(1/4:ℚ))^n * (halfPoch n * invFac (2*n)) by
            rw [mul_pow]; ring, fact_unit]
      norm_num
    _ = _ := by rw [he, one_mul]

theorem a_eq (n : ℕ) : a n = bin n * (1/4:ℚ)^n := by
  have he := congrArg (fun q : ℚ => q * invFac n^2 * (1/4:ℚ)^n) (choose_fact n)
  change bin n * (n.factorial:ℚ)^2 * invFac n^2 * (1/4:ℚ)^n =
    ((2*n).factorial:ℚ) * invFac n^2 * (1/4:ℚ)^n at he
  rw [mul_assoc (bin n), ← mul_pow, fact_unit, one_pow, mul_one, duplicate] at he
  rw [he, a]
  calc
    _ = (n.factorial * invFac n) * (4*(1/4:ℚ))^n * (halfPoch n * invFac n) := by
      rw [fact_unit]
      norm_num
    _ = _ := by rw [mul_pow]; ring

private lemma l_zero (n : ℕ) :
    ((n:ℚ)-h)*L₀ n 0 = bin n^5 / (-4096:ℚ)^n := by
  calc
    _ = (-1:ℚ)^n * (1/4)^n * a n^5 := by
      simp only [L₀, Nat.zero_le, if_true, Nat.add_zero, Nat.sub_zero, invHalf_zero]
      unfold scale a halfPoch
      ring
    _ = bin n^5 * ((-1:ℚ)*(1/4)*(1/4)^5)^n := by
      rw [a_eq, mul_pow, mul_pow, mul_pow, ← pow_mul, Nat.mul_comm n 5, pow_mul]
      ring
    _ = _ := by rw [div_eq_mul_inv (bin n^5), ← inv_pow, show (-1:ℚ)*(1/4)*(1/4)^5 = (-4096)⁻¹ by norm_num]

private lemma k_zero (n : ℕ) :
    (2*(n:ℚ)-h)*K₀ n 0 = bin n^4 * bin (2*n) / (2:ℚ)^(16*n) := by
  calc
    _ = scale (1/64) n * halfPoch (2*n) * invFac n^2 := by
      simp only [K₀, Nat.zero_le, if_true, Nat.add_zero, Nat.sub_zero, invHalf_zero]
      unfold halfPoch
      push_cast
      ring
    _ = (1/64)^n * a n^3 * bin n * a (2*n) := by
      rw [← choose_inv n]
      unfold scale a
      ring
    _ = bin n^4 * bin (2*n) * ((1/64:ℚ)*(1/4)^3*(1/4)^2)^n := by
      rw [a_eq, a_eq, mul_pow, mul_pow, mul_pow, ← pow_mul (1/4:ℚ) n 3,
          Nat.mul_comm n 3, pow_mul (1/4:ℚ) 3, pow_mul (1/4:ℚ) 2]
      ring
    _ = _ := by
      rw [pow_mul (2:ℚ) 16, div_eq_mul_inv (bin n^4 * bin (2*n)), ← inv_pow,
        show (1/64:ℚ)*(1/4)^3*(1/4)^2 = ((2:ℚ)^16)⁻¹ by norm_num]

private lemma d_diag (n : ℕ) :
    ((n:ℚ)-h)*D₀ n n = bin n^5 / (-(2:ℚ)^20)^n := by
  calc
    _ = (-1:ℚ)^n * scale (1/64) n * halfPoch n^2 * (halfPoch n * invFac (2*n))^2 := by
      rw [D₀, show 2*n-n=n by omega, ← two_mul n]
      unfold halfPoch
      ring
    _ = (-1:ℚ)^n * (1/64)^n * a n^5 * ((1/4)^n)^2 := by
      rw [inv_dup n]
      unfold scale a
      ring
    _ = bin n^5 * ((-1:ℚ)*(1/64)*(1/4)^5*(1/4)^2)^n := by
      rw [a_eq, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul (1/4:ℚ) n 5,
          Nat.mul_comm n 5, pow_mul (1/4:ℚ) 5, ← pow_mul (1/4:ℚ) n 2, Nat.mul_comm n 2,
          pow_mul (1/4:ℚ) 2]
      ring
    _ = _ := by
      rw [div_eq_mul_inv (bin n^5), ← inv_pow,
        show (-1:ℚ)*(1/64)*(1/4)^5*(1/4)^2 = (-(2:ℚ)^20)⁻¹ by norm_num]

private lemma v_shift (n k : ℕ) (hk : k ≤ n+1) :
    V L₀ (n+1) k = 4*(-1:ℚ)^(n+1+k)*((n:ℚ)+h)^3 * scale (1/4) n *
      prevHalf (n+1+k) * halfPoch (n+1-k) * invFac (n+1-k)^2 * invHalf k^2 := by
  rw [V, L₀, if_pos hk, Nat.cast_succ]
  linear_combination 16 * (-1:ℚ)^(n+1+k) * prevHalf (n+1+k) * halfPoch (n+1-k) *
    invFac (n+1-k)^2 * invHalf k^2 * scale_step (1/4) n

private lemma x_shift (n k : ℕ) (hk : k ≤ n+1) :
    X K₀ (n+1) k = 4*((n:ℚ)+h)^3 * scale (1/64) n *
      prevHalf (2*n+k+2) * invFac (n+1-k)^2 * invHalf k^3 := by
  rw [X, K₀, if_pos hk, Nat.cast_succ, show 2*(n+1)+k = 2*n+k+2 by omega]
  linear_combination 256 * prevHalf (2*n+k+2) * invFac (n+1-k)^2 *
    invHalf k^3 * scale_step (1/64) n

private lemma y_shift (n i : ℕ) (hi : i ≤ n) :
    X D₀ (n+1) i = 4*(-1:ℚ)^i*((n:ℚ)+h)^3 * scale (1/64) n *
      prevHalf (2*n-i+2) * invFac (n+i+1)^2 * halfPoch i^3 := by
  rw [X, D₀, Nat.cast_succ, show 2*(n+1)-i = 2*n-i+2 by omega,
    show n+1+i = n+i+1 by omega]
  linear_combination 256 * (-1:ℚ)^i * prevHalf (2*n-i+2) * invFac (n+i+1)^2 *
    halfPoch i^3 * scale_step (1/64) n

private lemma v_down (n k : ℕ) (hk : k ≤ n) :
    V L₀ (n+1) k * ((n:ℚ)-k+1)^2 =
      -4*((n:ℚ)+h)^3*(n+k-h)*(n-k+h)*L₀ n k := by
  rw [v_shift n k (by omega), L₀, if_pos hk, show n+1-k = n-k+1 by omega,
    show n+1+k = n+k+1 by omega, prevHalf, half_step, ← invFac_step (n-k),
    pow_succ (-1:ℚ), Nat.cast_sub hk, Nat.cast_add]
  ring

private lemma x_down (n k : ℕ) (hk : k ≤ n) :
    X K₀ (n+1) k * ((n:ℚ)-k+1)^2 =
      4*((n:ℚ)+h)^3*(2*n+k-h)*(2*n+k-h+1)*K₀ n k := by
  rw [x_shift n k (by omega), K₀, if_pos hk, show n+1-k = n-k+1 by omega,
    prevHalf, prevHalf, ← invFac_step (n-k), Nat.cast_sub hk]
  push_cast
  ring

private lemma y_down (n i : ℕ) (hi : i ≤ n) :
    X D₀ (n+1) i * ((n:ℚ)+i+1)^2 =
      4*((n:ℚ)+h)^3*(2*n-i-h)*(2*n-i-h+1)*D₀ n i := by
  rw [y_shift n i hi, D₀, prevHalf, prevHalf, ← invFac_step (n+i),
    Nat.cast_succ, Nat.cast_sub (show i ≤ 2*n by omega)]
  push_cast
  ring

lemma factorial_ratio₇ (n k : ℕ) (hk : k < n) :
    ratio₇ n ((k:ℚ)+1) (L₀ n k) (L₀ n (k+1)) (V L₀ (n+1) (k+1)) := by
  constructor
  · rw [L₀, if_pos hk.le, L₀, if_pos (show k+1 ≤ n from hk), show n-k = n-(k+1)+1 by omega,
      show n+(k+1) = n+k+1 by omega, half_step, prevHalf, pow_succ (-1:ℚ),
      ← invFac_step (n-(k+1)), ← invHalf_step k, Nat.cast_sub (show k+1 ≤ n from hk)]
    push_cast
    unfold h
    ring
  · simpa only [Nat.cast_succ] using v_down n (k+1) hk

lemma factorial_ratio₉ (n k : ℕ) (hk : k < n) :
    ratio₉ n ((k:ℚ)+1) (K₀ n k) (K₀ n (k+1)) (X K₀ (n+1) (k+1)) := by
  constructor
  · rw [K₀, if_pos hk.le, K₀, if_pos (show k+1 ≤ n from hk), show n-k = n-(k+1)+1 by omega,
      show 2*n+(k+1) = 2*n+k+1 by omega, prevHalf, ← invFac_step (n-(k+1)),
      ← invHalf_step k, Nat.cast_sub (show k+1 ≤ n from hk)]
    push_cast
    unfold h
    ring
  · simpa only [Nat.cast_succ] using x_down n (k+1) hk

lemma factorial_ratio₈ (n i : ℕ) (hi : i < n) :
    ratio₉ n (-(i:ℚ)) (D₀ n (i+1)) (D₀ n i) (X D₀ (n+1) i) := by
  constructor
  · rw [D₀, D₀, show 2*n-i = 2*n-(i+1)+1 by omega,
      show n+(i+1) = n+i+1 by omega, half_step, prevHalf, pow_succ (-1:ℚ),
      ← invFac_step (n+i), Nat.cast_sub (show i+1 ≤ 2*n by omega)]
    push_cast
    ring
  · simpa only [sub_neg_eq_add, neg_neg, sub_eq_add_neg] using y_down n i hi.le

private lemma v_diag (n : ℕ) :
    V L₀ (n+1) (n+1) = 4*((n:ℚ)+h)*(2*n+h)*(2*n-h)*L₀ n n := by
  rw [v_shift n (n+1) le_rfl, L₀, if_pos le_rfl, Nat.sub_self, Nat.sub_self,
    show n+1+(n+1)=n+n+2 by omega, prevHalf, prevHalf, ← invHalf_step n,
    pow_succ (-1:ℚ), pow_succ (-1:ℚ)]
  push_cast
  unfold h
  ring

private lemma x_diag (n : ℕ) :
    X K₀ (n+1) (n+1) = 4*(3*(n:ℚ)+h)*(3*n+h+1)*(3*n-h)*K₀ n n := by
  rw [x_shift n (n+1) le_rfl, K₀, if_pos le_rfl, Nat.sub_self, Nat.sub_self,
    show 2*n+(n+1)+2=2*n+n+3 by omega, prevHalf, prevHalf, prevHalf, ← invHalf_step n]
  push_cast
  unfold h
  ring

private lemma y_next (n : ℕ) :
    X D₀ (n+1) n = ((n:ℚ)+h)^2 * (((n:ℚ)-h)*D₀ n n) := by
  have hpos : 0 < (n:ℚ)+n+1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_lt_one
  apply mul_right_cancel₀ (pow_ne_zero 2 hpos.ne')
  rw [y_down n n le_rfl]
  unfold h
  ring

/-- The explicit factorial entries satisfy every input of the WZ proof. -/
theorem factorial_kernels : Kernels L₀ K₀ D₀ where
  above₇ n k hk := by rw [L₀, if_neg (Nat.not_le.mpr hk)]
  above₉ n k hk := by rw [K₀, if_neg (Nat.not_le.mpr hk)]
  initial₇ := l_zero
  initial₉ := k_zero
  zero_eq n := by simp [K₀, D₀]
  quotient₇ := factorial_ratio₇
  quotient₉ := factorial_ratio₉
  quotient₈ := factorial_ratio₈
  diagonal₇ := v_diag
  diagonal₉ := x_diag
  diagonal₈ := d_diag
  next₈ n := by rw [y_next, d_diag]

/-- The three finite reductions hold unconditionally, including at N=0. -/
theorem finite_rows (N : ℕ) :
    total t7 N = positive (V L₀) N ∧
    total t9 N = positive (X K₀) N ∧
    total t8 N = 4 * (positive (X K₀) N + nonpos (X D₀) N) := by
  have h₉ := rectangle factorial_kernels.wz₉ N
  refine ⟨rectangle factorial_kernels.wz₇ N, h₉, ?_⟩
  rw [acceleration factorial_kernels.extended N, h₉]

/-! The exponential input follows from the elementary Fermat quotient.
The logarithm need only be approximated modulo p². -/

def fermatQ (p : ℕ) := (2^(p-1)-1)/p
def logApprox (p : ℕ) : R p := 2*(fermatQ p : R p) - (p : R p)*(fermatQ p : R p)^2

variable {p r : ℕ}

private lemma small_coprime (hp : p.Prime) (j : ℕ) (hj : 0 < j) (hjp : j < p) :
    j.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (fun hd => hjp.not_ge (Nat.le_of_dvd hj hd))).symm

theorem fermatQ_eq (hp : p.Prime) (h5 : 5 < p) :
    (2:ℕ)^(p-1) = 1 + p * fermatQ p := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hc := small_coprime hp 2 (by omega) (by omega)
  have hu := pow_card_eq_one (x := ZMod.unitOfCoprime 2 hc)
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hu
  have hz := congrArg (fun z : (ZMod p)ˣ => (z:ZMod p)) hu
  have hmod : 1 ≡ 2^(p-1) [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime,
      Nat.cast_one] using hz.symm
  have hpos : 1 ≤ (2:ℕ)^(p-1) := Nat.pow_pos (by omega)
  have hd := (Nat.modEq_iff_dvd' hpos).mp hmod
  unfold fermatQ
  rw [Nat.mul_div_cancel' hd]
  omega

theorem explicit_exp (hp : p.Prime) (h5 : 5 < p) :
    ∃ u g e : R p, logApprox p ^ 2 = 2*u ∧ logApprox p * u = 3*g ∧
      c p = 1 + (p:R p)*logApprox p + (p:R p)^2*u + (p:R p)^3*e := by
  let q : R p := fermatQ p
  let u := 2*q^2 - 2*(p:R p)*q^3 + (p:R p)^2*q^4*(2:R p)⁻¹
  have h₂ : IsUnit (2:R p) := by
    have := (ZMod.isUnit_iff_coprime 2 (p^4)).mpr
      ((small_coprime hp 2 (by omega) (by omega)).pow_right 4)
    simpa using this
  have h₃ : IsUnit (3:R p) := by
    have := (ZMod.isUnit_iff_coprime 3 (p^4)).mpr
      ((small_coprime hp 3 (by omega) (by omega)).pow_right 4)
    simpa using this
  have hc : c p = (1+(p:R p)*q)^2 := by
    have hq := congrArg (fun z : ℕ => (z:R p)) (fermatQ_eq hp h5)
    change ((2^(p-1) : ℕ):R p) = ((1+p*fermatQ p : ℕ):R p) at hq
    push_cast at hq
    unfold c q
    rw [← hq, ← pow_mul, Nat.mul_comm, pow_mul, show (2:R p)^2 = 4 by norm_num]
  refine ⟨u, (3:R p)⁻¹ * (logApprox p * u), 2*q^3 - (p:R p)*q^4*(2:R p)⁻¹, ?_, ?_, ?_⟩
  · change (2*q-(p:R p)*q^2)^2 = 2*u
    unfold u
    linear_combination -(p:R p)^2 * q^4 * ZMod.mul_inv_of_unit _ h₂
  · rw [← mul_assoc, ZMod.mul_inv_of_unit _ h₃, one_mul]
  · rw [hc]
    unfold u logApprox q
    ring

theorem explicit_aux (hp : p.Prime) (h5 : 5 < p)
    (hL : (p:R p)^2 ∣ (∑ i ∈ range (p/2), weight₀ p i) - 2*logApprox p)
    (hJ : (p:R p) ∣ (∑ i ∈ range (p/2), weight₁ p i) - 2*(logApprox p)^2) :
    Aux p (logApprox p) (weight₀ p) (weight₁ p) :=
  ⟨explicit_exp hp h5, hL, hJ⟩

/-- Transfer for the actual factorial kernels. The remaining inputs concern
centered residues and their products, two harmonic sums, and the r=1 result. -/
theorem factorial_towers (hp : p.Prime) (h5 : 5 < p) (hr : 1 ≤ r)
    {v x y : Row p} {B : R p}
    (rv : Represents (rightSide (V L₀)) v) (rx : Represents (rightSide (X K₀)) x)
    (ry : Represents (leftSide (X D₀)) y)
    (hL : (p:R p)^2 ∣ (∑ i ∈ range (p/2), weight₀ p i) - 2*logApprox p)
    (hJ : (p:R p) ∣ (∑ i ∈ range (p/2), weight₁ p i) - 2*(logApprox p)^2)
    (dv : ProductData 3 v) (dx : ProductData 5 x) (dy : ProductData 3 y)
    (initial : Conclusion p 1 (7*(6:R p)⁻¹*(p:R p)^3*B)) :
    Conclusion p r (7*(6:R p)⁻¹*(p:R p)^3*B) :=
  kernel_towers hp h5 hr factorial_kernels rv rx ry (explicit_aux hp h5 hL hJ)
    dv dx dy initial

/-! The three consecutive quotients of the centered rows, expressed without
division so the endpoint arithmetic is explicit. Here M=(N-1)/2. -/

def adjacent (N s α β e₁ e₂ e₃ A B : ℚ) : Prop :=
  B * ((s+1+e₁*N/2)*(s+1+e₂*N/2)*(s+1+e₃*N/2)) =
  A * ((s+α*N/2)*(s+h-β*N/2)^2)

/-- Consecutive entries at s and s+1 for each of the three centered rows.
In the first two rows t=k=s+M+1. In the last t=-(k+1)=s-M. -/
theorem centered_quotients (n k : ℕ) (hk : k < n) :
    adjacent n ((k:ℚ)-((n:ℚ)/2+h)) 3 1 (-1) 1 1
      (V L₀ n k) (V L₀ n (k+1)) ∧
    adjacent n ((k:ℚ)-((n:ℚ)/2+h)) 5 1 1 1 1
      (X K₀ n k) (X K₀ n (k+1)) ∧
    adjacent n ((n:ℚ)/2-h-k-1) 3 3 (-1) (-1) (-1)
      (X D₀ n (k+1)) (X D₀ n k) := by
  have h₇ := (factorial_ratio₇ n k hk).1
  have h₉ := (factorial_ratio₉ n k hk).1
  have h₈ := (factorial_ratio₈ n k hk).1
  unfold adjacent V X
  unfold h at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -16*(n:ℚ)^3 * h₇
  · linear_combination -256*(n:ℚ)^3 * h₉
  · linear_combination -256*(n:ℚ)^3 * h₈

private lemma half_pos (n : ℕ) : 0 < halfPoch n := by
  induction n with
  | zero => rw [half_zero]; exact zero_lt_one
  | succ n ih =>
    rw [half_step]
    exact mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num [h])) ih

private lemma invFac_ne (n : ℕ) : invFac n ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

private lemma prev_ne (n : ℕ) : prevHalf n ≠ 0 := by
  intro hn
  have he := half_pos n
  rw [halfPoch, hn, mul_zero] at he
  exact lt_irrefl _ he

private lemma scale_ne (n : ℕ) (d : ℚ) (hd : d ≠ 0) : scale d n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (mul_ne_zero (half_pos n).ne' (invFac_ne n))) (pow_ne_zero _ hd)

/-- Nonvanishing of all entries, in particular the three normalizing centers. -/
theorem entries_nonzero (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    V L₀ n k ≠ 0 ∧ X K₀ n k ≠ 0 ∧ X D₀ n k ≠ 0 := by
  have hn' : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hJ : invHalf k ≠ 0 := inv_ne_zero (half_pos k).ne'
  unfold V X L₀ K₀ D₀
  rw [if_pos hk, if_pos hk]
  have hV := mul_ne_zero (show (16:ℚ) ≠ 0 by norm_num) (pow_ne_zero 3 hn')
  have hX := mul_ne_zero (show (256:ℚ) ≠ 0 by norm_num) (pow_ne_zero 3 hn')
  have hm (i : ℕ) : (-1:ℚ)^i ≠ 0 := pow_ne_zero i (by norm_num)
  have h₇ := scale_ne n (1/4) (by norm_num)
  have h₉ := scale_ne n (1/64) (by norm_num)
  refine ⟨mul_ne_zero hV ?_, mul_ne_zero hX ?_, mul_ne_zero hX ?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (hm _) h₇) (prev_ne _)) (half_pos _).ne')
      (pow_ne_zero _ (invFac_ne _))) (pow_ne_zero _ hJ)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₉ (prev_ne _))
      (pow_ne_zero _ (invFac_ne _))) (pow_ne_zero _ hJ)
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hm _) h₉)
      (prev_ne _)) (pow_ne_zero _ (invFac_ne _))) (pow_ne_zero _ (half_pos _).ne')

end
end Four.Tower

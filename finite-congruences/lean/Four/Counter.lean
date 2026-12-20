import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Guo–Schlosser, Conjecture 3, at d = 5, r = 1, n = 12 and M = 7

The admissibility condition 2n+r ≡ 0 (mod d) holds, and (dn−2n−r)/d = 7.
We refute the strengthening with the additional factor [n] by showing that
[12] does not divide the **reduced** numerator of the original rational sum.
This is independent of the positive congruence modulo Φ₁₂⁴.

For the common denominator D, Φ₃¹⁰ divides D by the two factors with exponents
15 and 30. If [12] divided the reduced numerator, coprimality would then give
Φ₃¹¹ ∣ N for the cleared numerator N. As Φ₃ is monic this divisibility would
hold in ℤ[X]. We contradict it by evaluating at X = 3, where Φ₃(3) = 13.
-/

noncomputable section
namespace Four.Counter
open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- The q-integer [t]. -/
def bracket (q : R) (t : ℕ) := ∑ j ∈ range t, q^j

/-- The finite product (q^x; q⁵)ₜ. -/
def rise (q : R) (x t : ℕ) := ∏ j ∈ range t, (1-q^(x+5*j))

/-- The numerator before cancelling common factors. -/
def num (q : R) :=
  ∑ k ∈ range 8, bracket q (10*k+1) * q^(5*k) *
    (rise q 1 k * rise q (5+5*k) (7-k))^5

def den (q : R) := (rise q 5 7)^5

lemma num_map {S : Type*} [CommRing S] (f : R →+* S) (q : R) :
    f (num q) = num (f q) := by
  simp only [num, bracket, rise, map_sum, map_prod, map_pow, map_mul, map_sub, map_one]

lemma den_map {S : Type*} [CommRing S] (f : R →+* S) (q : R) :
    f (den q) = den (f q) := by
  simp only [den, rise, map_prod, map_pow, map_sub, map_one]

/-- The third cyclotomic polynomial evaluated at q. -/
def phi (q : R) := q^2 + (q + 1)

lemma phi_monic : (phi (X : ℤ[X])).Monic := by
  apply monic_X_pow_add
  rw [← C_1, degree_X_add_C]
  norm_num

lemma bracket12 : phi (X : ℚ[X]) ∣ bracket (X : ℚ[X]) 12 := by
  refine ⟨1 + X^3 + X^6 + X^9, ?_⟩
  simp only [phi,bracket,sum_range_succ,sum_range_zero]
  ring

lemma den_div : (phi (X : ℚ[X]))^10 ∣ den (X : ℚ[X]) := by
  have h3 : phi (X : ℚ[X]) ∣ 1 - (X : ℚ[X])^3 := by
    refine ⟨1-X,?_⟩
    unfold phi
    ring
  have h (n : ℕ) : phi (X : ℚ[X]) ∣ 1 - (X : ℚ[X])^(3*n) := by
    rw [pow_mul]
    apply dvd_trans h3
    exact ⟨∑ i ∈ range n, ((X : ℚ[X])^3)^i, (mul_comm _ _).trans (geom_sum_mul_neg _ _) |>.symm⟩
  change _ ∣ (∏ j ∈ range 7, (1-(X:ℚ[X])^(5+5*j)))^5
  rw [show 10 = 2*5 from rfl,pow_mul]
  apply pow_dvd_pow_of_dvd
  rw [pow_two, ←mul_prod_erase _ _ (show 2 ∈ range 7 by decide)]
  apply mul_dvd_mul (h 5)
  rw [←mul_prod_erase _ _ (show 5 ∈ (range 7).erase 2 by decide)]
  exact dvd_mul_of_dvd_left (h 10) _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 500000 in
lemma evalnum : num (3:ℤ) % (13^11) = 827150951094 := by
  decide +kernel

lemma num_not_dvd : ¬(phi (X : ℚ[X]))^11 ∣ num (X:ℚ[X]) := by
  intro h
  let f := Int.castRingHom ℚ
  have hm : (phi (X:ℤ[X])^11).map f ∣ (num (X:ℤ[X])).map f := by
    change (mapRingHom f) _ ∣ (mapRingHom f) _
    rw [num_map, _root_.map_pow]
    simp only [phi, _root_.map_pow, _root_.map_add, _root_.map_one]
    have hx : mapRingHom f X = X := map_X f
    rw [hx]
    exact h
  have hZ := (map_dvd_map f Int.cast_injective (phi_monic.pow 11)).mp hm
  let g := evalRingHom (3:ℤ)
  have hz : g ((phi (X:ℤ[X]))^11) ∣ g (num (X:ℤ[X])) := _root_.map_dvd g hZ
  rw [num_map, _root_.map_pow] at hz
  simp only [phi, _root_.map_pow, _root_.map_add, _root_.map_one] at hz
  have hx : g X = 3 := eval_X
  rw [hx,show (3:ℤ)^2+(3+1)=13 by norm_num] at hz
  have h0 := Int.emod_eq_zero_of_dvd hz
  rw [evalnum] at h0
  norm_num at h0

/-- The eight terms with k = 0, …, 7, with their own denominators. -/
def original {K : Type*} [Field K] (q : K) : K :=
  ∑ k ∈ range 8, bracket q (10*k+1) * q^(5*k) * (rise q 1 k)^5 / (rise q 5 k)^5

lemma den_ne : den (X:ℚ[X]) ≠ 0 := by
  intro h
  have e := congrArg (evalRingHom (0:ℚ)) h
  rw [den_map, show evalRingHom (0:ℚ) X = 0 from eval_X, _root_.map_zero] at e
  have hz : ∀ j : ℕ, (0:ℚ)^(5+5*j) = 0 := by
    intro j
    rw [pow_add, zero_pow (by decide : 5 ≠ 0), zero_mul]
  simp [den, rise, hz] at e

lemma split_rise {k : ℕ} (q : R) (hk : k ≤ 7) :
    rise q 5 7 = rise q 5 k * rise q (5+5*k) (7-k) := by
  unfold rise
  conv_lhs => rw [← Nat.add_sub_of_le hk, prod_range_add]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [Nat.mul_add, ← Nat.add_assoc]

lemma common_den {K : Type*} [Field K] (q : K) (h : den q ≠ 0) :
    original q = num q / den q := by
  apply (eq_div_iff h).mpr
  unfold original num
  rw [sum_mul]
  refine sum_congr rfl (fun k hk => ?_)
  have hR := split_rise q (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [den, hR, mul_pow] at h ⊢
  rw [← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul h), mul_pow, mul_assoc]

def S : RatFunc ℚ :=
  original (algebraMap ℚ[X] (RatFunc ℚ) X)

/-- Even the factor [12] alone fails for the reduced numerator. -/
theorem counterexample : ¬bracket (X:ℚ[X]) 12 ∣ S.num := by
  intro h
  have hp := dvd_trans bracket12 h
  have cop := (RatFunc.isCoprime_num_denom S).of_isCoprime_of_dvd_left hp
  apply num_not_dvd
  apply (cop.pow_left (m := 11)).dvd_of_dvd_mul_right
  have hd : S.num * den (X:ℚ[X]) = num (X:ℚ[X]) * S.denom := by
    apply (RatFunc.num_mul_eq_mul_denom_iff den_ne).mpr
    rw [num_map,den_map]
    apply common_den
    rw [← den_map]
    exact RatFunc.algebraMap_ne_zero den_ne
  rw [← hd, show 11=1+10 from rfl, pow_add, pow_one]
  exact mul_dvd_mul hp den_div

end Four.Counter
end

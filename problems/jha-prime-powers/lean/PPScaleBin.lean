import PPBlock
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.GCD.BigOperators
open Finset Polynomial
namespace Four.PrimeBlocks

def block (p j : ℕ) := ∏ i ∈ range (p-1), (p*j+i+1)
def unitPart (p j : ℕ) := ∏ k ∈ range j, block p k

private theorem eval_block {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    (blockPoly p).eval (-(p*j : ℤ)) = block p j := by
  have hp' := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hp'
  have he : Even (p-1) := ⟨k, by omega⟩
  simp only [blockPoly, eval_prod, eval_sub, eval_X, eval_C, block, Nat.cast_prod]
  calc
    _ = ∏ i ∈ range (p-1), (-1:ℤ)*(p*j+i+1) := by
      apply prod_congr rfl; intro i _
      push_cast; ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range, he.neg_one_pow, one_mul]; push_cast; rfl

theorem block_modEq {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    block p j ≡ block p 0 [MOD p^3] := by
  have hj := block_congr hp (-(j:ℤ))
  have h := eval_block hp 0
  simp only [Nat.cast_zero, mul_zero, neg_zero] at h
  rw [mul_neg, eval_block hp j, h] at hj
  apply Nat.ModEq.symm
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  simpa only [Nat.cast_pow] using hj

theorem unitPart_modEq {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    unitPart p j ≡ (block p 0)^j [MOD p^3] := by
  induction j with
  | zero => simp [unitPart, Nat.ModEq.refl]
  | succ j ih =>
    rw [unitPart, prod_range_succ, pow_succ]
    exact ih.mul (block_modEq hp j)

theorem unitPart_coprime {p : ℕ} [Fact p.Prime] (j : ℕ) : p.Coprime (unitPart p j) := by
  have hp : Nat.Prime p := Fact.out
  simp only [unitPart, Nat.coprime_prod_right_iff, block, mem_range]
  intro k _ i hi
  apply hp.coprime_iff_not_dvd.mpr
  rw [show p*k+i+1=p*k+(i+1) by omega, Nat.dvd_add_right (dvd_mul_right p k)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem split_factorial {p : ℕ} (hp : 0 < p) (j : ℕ) :
    (p*j).factorial = p^j*j.factorial*unitPart p j := by
  induction j with
  | zero => simp [unitPart]
  | succ j ih =>
    have step : (p*j+p).factorial = (p*j).factorial*block p j*(p*(j+1)) := by
      rw [Nat.factorial_eq_prod_range_add_one (p*j+p), prod_range_add,
        ← Nat.factorial_eq_prod_range_add_one]
      have h : ∏ x ∈ range p, (p*j+x+1) = block p j*(p*(j+1)) := by
        conv_lhs => arg 1; rw [show p=p-1+1 by omega]
        rw [prod_range_succ]
        unfold block
        congr 1
        rw [Nat.mul_succ]
        omega
      rw [h]; ring
    rw [Nat.mul_succ, step, ih, pow_succ, Nat.factorial_succ]
    simp only [unitPart, prod_range_succ]
    ring

/-- Exact identity before reducing the ratio of the two central binomial coefficients. -/
theorem central_cross {p : ℕ} (hp : 0 < p) (j : ℕ) :
    ((2*(p*j)).choose (p*j))*(unitPart p j)^2 =
      ((2*j).choose j)*unitPart p (2*j) := by
  have hc (t : ℕ) : (2*t).choose t*t.factorial^2=(2*t).factorial := by
    rw [two_mul, sq, ← mul_assoc, Nat.add_choose_mul_factorial_mul_factorial]
  have a := hc (p*j)
  conv at a => rhs; rw [show 2*(p*j)=p*(2*j) by ring, split_factorial hp (2*j), ← hc j, pow_mul']
  rw [split_factorial hp j] at a
  have hn : p^j*j.factorial ≠ 0 := by positivity
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  convert a using 1 <;> ring

/-- A denominator prime to p and numerator congruent to it modulo p³, valid
even when p divides the smaller central binomial coefficient. -/
theorem central_ratio {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    ∃ n d : ℕ, p.Coprime d ∧ n ≡ d [MOD p^3] ∧
      (Four.Tower.bin (p*j) / Four.Tower.bin j : ℚ) * d = n := by
  have hp' : Nat.Prime p := Fact.out
  refine ⟨unitPart p (2*j), (unitPart p j)^2, (unitPart_coprime j).pow_right 2, ?_, ?_⟩
  · calc
      _ ≡ (block p 0)^(2*j) [MOD p^3] := unitPart_modEq hp _
      _ = ((block p 0)^j)^2 := by rw [Nat.mul_comm, pow_mul]
      _ ≡ _ [MOD p^3] := ((unitPart_modEq hp j).pow 2).symm
  · have he := central_cross hp'.pos j
    have hq : Four.Tower.bin (p*j)*(↑((unitPart p j)^2):ℚ) =
        Four.Tower.bin j*(unitPart p (2*j)) := by
      unfold Four.Tower.bin
      exact_mod_cast he
    have nz : Four.Tower.bin j ≠ 0 := by
      unfold Four.Tower.bin
      exact_mod_cast (Nat.choose_pos (show j ≤ 2*j by omega)).ne'
    field_simp [nz]
    linear_combination hq

/-- The scale of the normalized central binomial sequence at multiples of p.
The witnesses state that c^j a_(pj)/a_j has residue 1 modulo p³. -/
theorem normalized_ratio {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    ∃ n d : ℕ, p.Coprime d ∧ n ≡ d [MOD p^3] ∧
      (((4:ℚ)^(p-1))^j * Four.Tower.a (p*j) / Four.Tower.a j) * d = n := by
  obtain ⟨n,d,hd,hn,he⟩ := central_ratio hp j
  refine ⟨n,d,hd,hn,?_⟩
  have e : p*j = (p-1)*j+j := by
    calc
      p*j = ((p-1)+1)*j := by congr 1; omega
      _ = _ := by ring
  have eq : ((4:ℚ)^(p-1))^j * (1/4:ℚ)^(p*j) = (1/4:ℚ)^j := by
    rw [← pow_mul, e, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  rw [Four.Tower.a_eq, Four.Tower.a_eq, mul_left_comm, eq, mul_div_mul_right _ _ (by positivity)]
  exact he

end Four.PrimeBlocks

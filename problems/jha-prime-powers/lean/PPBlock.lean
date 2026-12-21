import Four.TowerExtra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-! Congruence of the unit factorial blocks at successive multiples of a prime. -/
open Finset Polynomial
namespace Four.PrimeBlocks

/-- The monic polynomial with roots 1, …, p-1 over the integers. -/
noncomputable def blockPoly (p : ℕ) : ℤ[X] :=
  ∏ i ∈ range (p-1), (X - C (↑(i+1):ℤ))

private theorem full {p : ℕ} [Fact p.Prime] :
    (∏ i ∈ range p, (X - C (i : ZMod p))) = X^p - X := by
  have hp : p.Prime := Fact.out
  have hroot := FiniteField.roots_X_pow_card_sub_X (ZMod p)
  rw [ZMod.card] at hroot
  have hmon : (X^p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.one_lt)
  have hh := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon (by
    rw [hroot, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt]
    simp)
  rw [hroot] at hh
  change (∏ x : ZMod p, (X - C x)) = _ at hh
  rw [← hh, ← Fin.prod_univ_eq_prod_range]
  calc
    _ = ∏ i : Fin p, (X - C ((ZMod.finEquiv p) i)) := by
      apply prod_congr rfl
      intro i _
      congr 2
      have hv : ((ZMod.finEquiv p) i).val = i.val := by cases p with | zero => exact False.elim (Nat.not_prime_zero hp) | succ _ => rfl
      rw [← hv, ZMod.natCast_zmod_val]
    _ = _ := (ZMod.finEquiv p).toEquiv.prod_comp (fun x : ZMod p => X - C x)

private theorem second_coeff {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (p : ℤ) ∣ (blockPoly p).coeff 2 := by
  have h := full (p:=p)
  let f := Int.castRingHom (ZMod p)
  have eqp : (blockPoly p).map f * X = X^p-X := by
    conv at h => lhs; arg 1; rw [show p=p-1+1 by omega]
    rw [prod_range_succ'] at h
    simpa [blockPoly, Polynomial.map_prod, Polynomial.map_sub, f] using h
  have hh := congrArg (fun g : (ZMod p)[X] => g.coeff 3) eqp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa [coeff_mul_X, coeff_map, f, coeff_X_pow, coeff_X, show p ≠ 3 by omega,
    show 3 ≠ p by omega] using hh

private theorem block_at_prime {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (blockPoly p).eval (p:ℤ) = (blockPoly p).eval 0 := by
  have hodd := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have he : Even (p-1) := by obtain ⟨k,hk⟩ := hodd; exact ⟨k, by omega⟩
  simp only [blockPoly, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
  calc
    _ = ∏ i ∈ range (p-1), ((↑(p-1-1-i+1)):ℤ) := by
      apply prod_congr rfl; intro i hi
      have hi := mem_range.mp hi
      omega
    _ = ∏ i ∈ range (p-1), (↑(i+1):ℤ) := prod_range_reflect (fun i => (↑(i+1):ℤ)) _
    _ = ∏ i ∈ range (p-1), -(↑(i+1):ℤ) := by
      rw [show (∏ i ∈ range (p-1), -(↑(i+1):ℤ)) = ∏ i ∈ range (p-1), (-1:ℤ)*(↑(i+1):ℤ) by simp, prod_mul_distrib]
      simp [he.neg_one_pow]

private theorem eval_three (P : ℤ[X]) (x : ℤ) :
    P.eval x = P.coeff 0 + x*P.coeff 1 + x^2*P.coeff 2 + x^3*P.divX.divX.divX.eval x := by
  have step (Q : ℤ[X]) := congrArg (fun H : ℤ[X] => H.eval x) (X_mul_divX_add Q)
  have e := step P
  have f := step P.divX
  have g := step P.divX.divX
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX] at e f g
  linear_combination -e - x*f - x^2*g

private theorem low_coeffs {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    ∃ v u : ℤ, (blockPoly p).coeff 1 = (p:ℤ)^2*v ∧ (blockPoly p).coeff 2 = (p:ℤ)*u := by
  let P := blockPoly p
  obtain ⟨u,hu⟩ := second_coeff hp
  change P.coeff 2 = (p:ℤ)*u at hu
  have h := eval_three P p
  rw [show P.eval (p:ℤ) = P.eval 0 from block_at_prime hp, ← coeff_zero_eq_eval_zero,  hu] at h
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hc : P.coeff 1 = - (p:ℤ)^2*(u+P.divX.divX.divX.eval (p:ℤ)) := by
    apply mul_left_cancel₀ hp0
    linear_combination -h
  refine ⟨-(u+P.divX.divX.divX.eval (p:ℤ)),u,?_,hu⟩
  rw [hc]; ring

/-- The full block of nonmultiples of p has the same product modulo p³ at every offset p*j. -/
theorem block_congr {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℤ) :
    (p:ℤ)^3 ∣ (blockPoly p).eval (p*j) - (blockPoly p).eval 0 := by
  let P := blockPoly p
  obtain ⟨v,u,hc,hu⟩ := low_coeffs hp
  change P.coeff 1 = (p:ℤ)^2*v at hc
  change P.coeff 2 = (p:ℤ)*u at hu
  change (p:ℤ)^3 ∣ P.eval (p*j)-P.eval 0
  rw [eval_three P (p*j), ← coeff_zero_eq_eval_zero,  hu, hc]
  refine ⟨v*j+u*j^2+j^3*P.divX.divX.divX.eval (p*j), ?_⟩
  ring

private theorem eval_four (P : ℤ[X]) (x : ℤ) :
    P.eval x = P.coeff 0 + x*P.coeff 1 + x^2*P.coeff 2 + x^3*P.coeff 3 +
      x^4*P.divX.divX.divX.divX.eval x := by
  have e := congrArg (fun T : ℤ[X] => T.eval x) (X_mul_divX_add P.divX.divX.divX)
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX] at e
  linear_combination eval_three P x - x^3*e

/-- A shift by p² on a block based at a multiple of p preserves its product modulo p⁴. -/
theorem block_shift_four {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j k : ℤ) :
    (p:ℤ)^4 ∣ (blockPoly p).eval (p*j+p^2*k) - (blockPoly p).eval (p*j) := by
  let P := blockPoly p
  obtain ⟨v,u,hv,hu⟩ := low_coeffs hp
  change P.coeff 1 = (p:ℤ)^2*v at hv
  change P.coeff 2 = (p:ℤ)*u at hu
  change (p:ℤ)^4 ∣ P.eval (p*j+p^2*k) - P.eval (p*j)
  rw [eval_four P (p*j+p^2*k), eval_four P (p*j), hv, hu]
  refine ⟨v*k+u*(2*j*k+p*k^2)+P.coeff 3*(3*j^2*k+3*p*j*k^2+p^2*k^3)
    +(j+p*k)^4*P.divX.divX.divX.divX.eval (p*j+p^2*k)
    -j^4*P.divX.divX.divX.divX.eval (p*j), ?_⟩
  ring

end Four.PrimeBlocks

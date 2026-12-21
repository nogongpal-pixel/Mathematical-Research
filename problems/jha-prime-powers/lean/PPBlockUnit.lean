import PPScaleBin
open Finset Polynomial
namespace Four.PrimeBlocks
open Four.Tower (R Reduced)

theorem normalized_unit {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    ∃ e : R p, Reduced p (((4:ℚ)^(p-1))^j * Four.Tower.a (p*j) / Four.Tower.a j)
      (1+(p:R p)^3*e) := by
  obtain ⟨n,d,hd,hn,hq⟩ := normalized_ratio hp j
  have hu : IsUnit (d:R p) := (ZMod.isUnit_iff_coprime _ _).mpr (hd.symm.pow_right 4)
  have hp' : Nat.Prime p := Fact.out
  have hm := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hn.symm)
  obtain ⟨t,ht⟩ := hm
  have e := congrArg (fun z : ℤ => (z:R p)) ht
  push_cast at e
  refine ⟨(t:R p)*(d:R p)⁻¹, (n:ℤ), d, hp'.coprime_iff_not_dvd.mp hd, by exact_mod_cast hq, ?_⟩
  push_cast
  have hd' := ZMod.mul_inv_of_unit (d:R p) hu
  linear_combination e - (p:R p)^3*(t:R p)*hd'

private theorem neg_eval {p : ℕ} [Fact p.Prime] (hp : 5 < p) (x : ℤ) :
    (blockPoly p).eval (-x) = ∏ i ∈ range (p-1), (x+↑(i+1)) := by
  have hodd := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hodd
  have he : Even (p-1) := ⟨k, by omega⟩
  simp only [blockPoly, eval_prod, eval_sub, eval_X, eval_C]
  calc
    _ = ∏ i ∈ range (p-1), (-1:ℤ)*(x+↑(i+1)) := by
      apply prod_congr rfl; intro i _; ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range, he.neg_one_pow, one_mul]

/-- All the unscaled factors in one complete p-block contribute 1 modulo p⁴
when the numerator of their increment is a multiple of p². -/
theorem full_block_unit {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) (k : R p) :
    ∏ i ∈ range (p-1), (1 + (p:R p)^2*k*((p:R p)*j+(i+1:ℕ))⁻¹) = 1 := by
  have hp' : Nat.Prime p := Fact.out
  have hz : ∀ i ∈ range (p-1), IsUnit ((p:R p)*j+(i+1:ℕ)) := by
    intro i hi
    have hi := mem_range.mp hi
    rw [← Nat.cast_mul, ← Nat.cast_add]
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    apply hp'.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_add_right (dvd_mul_right p j)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hu : IsUnit (∏ i ∈ range (p-1), ((p:R p)*j+(i+1:ℕ))) := by
    generalize heq : range (p-1) = s at hz ⊢
    clear heq
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha]
      exact (hz a (mem_insert_self ..)).mul (ih fun i hi => hz i (mem_insert_of_mem hi))
  have h := block_shift_four hp (-(j:ℤ)) (-(k.val:ℤ))
  rw [show (p:ℤ)*(-j)+p^2*(-(k.val:ℤ)) = -(p*j+p^2*k.val) by ring,
    mul_neg, neg_eval hp, neg_eval hp] at h
  have h' : (∏ i ∈ range (p-1), ((p:R p)*j+(p:R p)^2*k+(i+1:ℕ))) =
      ∏ i ∈ range (p-1), ((p:R p)*j+(i+1:ℕ)) := by
    obtain ⟨e,he⟩ := h
    have hh := congrArg (fun z : ℤ => (z:R p)) he
    push_cast at hh
    have hval : (k.val:R p) = k := ZMod.natCast_zmod_val _
    rw [hval, ← Nat.cast_pow p 4, ZMod.natCast_self, zero_mul, sub_eq_zero] at hh
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  apply hu.mul_right_cancel
  rw [one_mul, ← prod_mul_distrib, ← h']
  apply prod_congr rfl
  intro i hi
  have hunit := ZMod.mul_inv_of_unit _ (hz i hi)
  linear_combination (p:R p)^2*k*hunit

end Four.PrimeBlocks

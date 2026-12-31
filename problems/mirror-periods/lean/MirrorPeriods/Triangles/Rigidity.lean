module

public import MirrorPeriods.Triangles.Obstruction
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# A sparse polynomial bound and a rigid row-degree histogram
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Polynomial Finset

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {p : K[X]} {d : ℕ}


noncomputable def strip (p : K[X]) (n : ℕ) : K[X] := X*p.derivative - C (n:K)*p

omit [IsDomain K] [CharZero K] in
theorem strip_coeff (p : K[X]) (n i : ℕ) :
    (strip p n).coeff i = ((i:K)-n)*p.coeff i := by
  rw [strip,coeff_sub,coeff_C_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
    ring

omit [IsDomain K] [CharZero K] in
theorem strip_support (p : K[X]) (n : ℕ) :
    (strip p n).support ⊆ p.support.erase n := by
  intro i hi
  rw [mem_support_iff,strip_coeff] at hi
  rw [mem_erase,mem_support_iff]
  exact ⟨by rintro rfl; simp at hi,fun h => hi (by rw [h,mul_zero])⟩

omit [IsDomain K] [CharZero K] in
theorem natDegree_pos (h₀ : p.coeff 0 ≠ 0) (hd : (X+1)^(d+1) ∣ p) :
    0 < p.natDegree := by
  by_contra! hn
  have he := eq_C_of_natDegree_le_zero hn
  obtain ⟨r,hr⟩ := hd
  have ht := congrArg (eval (-1 : K)) (he.symm.trans hr)
  simp [h₀] at ht

/-- A nonzero constant term and multiplicity d at −1 force at least d other terms. -/
theorem sparse (h₀ : p.coeff 0 ≠ 0) (hd : (X+1)^d ∣ p) : d < p.support.card := by
  induction d generalizing p with
  | zero => exact card_pos.mpr ⟨0,mem_support_iff.mpr h₀⟩
  | succ d ih =>
    have hp := natDegree_pos h₀ hd
    have hx : (strip p p.natDegree).coeff 0 ≠ 0 := by
      rw [strip_coeff]
      exact mul_ne_zero (by simp [hp.ne']) h₀
    have hh : (X+1)^d ∣ strip p p.natDegree := by
      refine dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hd) _) ?_
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ d.le_succ) hd) _
    have hm := natDegree_mem_support_of_nonzero (show p ≠ 0 by intro h; simp [h] at h₀)
    exact lt_of_le_of_lt (ih hx hh) ((card_le_card (strip_support _ _)).trans_lt
      (card_erase_lt_of_mem hm))

/-- Equality of every level size when the total sizes agree.
Here H j denotes a column tail, and I j the set of its possible row indices. -/
theorem histogram (J : Finset ℕ) (H : ℕ → K[X]) (I : ℕ → Finset ℕ) (D : ℕ → ℕ)
    (h₀ : ∀ j ∈ J, (H j).coeff 0 = 0)
    (hs : ∀ j ∈ J, (H j).support ⊆ I j)
    (hd : ∀ j ∈ J, (X+1)^(D j) ∣ H j - 1)
    (he : ∑ j ∈ J, D j = ∑ j ∈ J, (I j).card) :
    ∀ j ∈ J, D j = (I j).card := by
  refine (sum_eq_sum_iff_of_le ?_).mp he
  intro j hj
  have hc : (H j - 1).coeff 0 ≠ 0 := by simp [h₀ j hj]
  have hh := sparse hc (hd j hj)
  have ht : (H j - 1).support ⊆ insert 0 (I j) := by
    intro i hi
    rw [mem_insert]
    by_cases hx : i = 0
    · exact Or.inl hx
    apply Or.inr
    apply hs j hj
    simpa [mem_support_iff,coeff_one,hx] using hi
  have hb := (card_le_card ht).trans (card_insert_le _ _)
  omega

end MirrorPeriods.Triangles

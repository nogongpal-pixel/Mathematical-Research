module

public import MirrorPeriods.IndexExtra.Envelope

/-!
# A quantitative integer relation by a finite pigeonhole argument
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial Finset

variable {ι : Type} [Fintype ι] {W D : ℕ}

/-- Independent nonnegative integer choices for the input coefficients. -/
abbrev Choices (ι : Type) (W : ℕ) := ι → Fin (2^(3*(W+2)))

def vectorCoeff (p : ι → ℤ[X]) (x : Choices ι W) (j : ℕ) : ℤ :=
  ∑ i, (x i).val * (p i).coeff j

variable {p : ι → ℤ[X]}

omit [Fintype ι] in
theorem choices_bound (x : Choices ι W) (i : ι) : ((x i).val : ℤ) ≤ 2^(3*(W+2)) := by
  exact_mod_cast (x i).isLt.le

theorem card_sum_bound {f : ι → ℤ} {b : ℕ}
    (hc : Fintype.card ι ≤ 2^W) (hf : ∀ i, f i ≤ 2^b) :
    ∑ i, f i ≤ 2^(W+b) := by
  apply (sum_le_sum (s := univ) (fun i _ => hf i)).trans
  rw [sum_const, card_univ, nsmul_eq_mul, pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

theorem vectorCoeff_bound (hc : Fintype.card ι ≤ 2^W)
    (hp : ∀ i, Tiny (p i) W) (x : Choices ι W) (j : ℕ) :
    |vectorCoeff p x j| ≤ 2^(5*W+6) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [show 5*W+6 = W+(3*(W+2)+W) by omega]
  apply card_sum_bound hc
  intro i
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), pow_add]
  exact mul_le_mul (choices_bound x i) ((hp i).coeff j) (abs_nonneg _) (by positivity)

theorem offset_bound {x : ℤ} (hx : |x| ≤ 2^(5*W+6)) :
    (x + 2^(5*W+6)).toNat < 2^(5*(W+2)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  apply (Int.toNat_lt (by omega)).mpr
  push_cast
  rw [show 5*(W+2) = 5*W+6+4 by omega, pow_add _ (5*W+6) 4]
  nlinarith [show 0 < (2 : ℤ)^(5*W+6) from by positivity]

def output (hc : Fintype.card ι ≤ 2^W) (hp : ∀ i, Tiny (p i) W)
    (x : Choices ι W) (j : Fin D) : Fin (2^(5*(W+2))) :=
  ⟨(vectorCoeff p x j.val + 2^(5*W+6)).toNat, offset_bound (vectorCoeff_bound hc hp x j.val)⟩

theorem short_collision (hc : Fintype.card ι ≤ 2^W) (hp : ∀ i, Tiny (p i) W)
    (hD : 5*D < 3*Fintype.card ι) :
    ∃ x y : Choices ι W, x ≠ y ∧ ∀ j, j < D → vectorCoeff p x j = vectorCoeff p y j := by
  classical
  have hcard : Fintype.card (Fin D → Fin (2^(5*(W+2)))) < Fintype.card (Choices ι W) := by
    unfold Choices
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    rw [mul_right_comm, mul_right_comm 3]
    exact Nat.mul_lt_mul_of_pos_right hD (by omega)
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (output (D := D) hc hp) hcard
  refine ⟨x,y,hxy,?_⟩
  intro j hj
  have hh := congrArg Fin.val (congrFun he ⟨j,hj⟩)
  simp only [output] at hh
  have hx := (abs_le.mp (vectorCoeff_bound hc hp x j)).1
  have hy := (abs_le.mp (vectorCoeff_bound hc hp y j)).1
  omega

theorem short_relation (hc : Fintype.card ι ≤ 2^W) (hp : ∀ i, Tiny (p i) W)
    (hd : ∀ i, (p i).natDegree < D) (hD : 5*D < 3*Fintype.card ι) :
    ∃ a : ι → ℤ, (∑ i, C (a i) * p i) = 0 ∧ (∃ i, a i ≠ 0) ∧
      ∑ i, |a i| ≤ 2^(4*W+6) := by
  obtain ⟨x,y,hxy,he⟩ := short_collision hc hp hD
  refine ⟨fun i => (x i).val - ((y i).val : ℤ), ?_, ?_, ?_⟩
  · ext j
    simp only [finsetSum_coeff, coeff_C_mul, sub_mul, sum_sub_distrib, coeff_zero]
    by_cases hj : j < D
    · exact sub_eq_zero.mpr (he j hj)
    have h0 (i : ι) := coeff_eq_zero_of_natDegree_lt ((hd i).trans_le (le_of_not_gt hj))
    simp only [h0, mul_zero, sum_const_zero, sub_zero]
  · by_contra ht
    apply hxy
    funext i
    apply Fin.ext
    by_contra hi
    apply ht
    exact ⟨i,by dsimp; omega⟩
  rw [show 4*W+6 = W+3*(W+2) by omega]
  apply card_sum_bound hc
  intro i
  have hx := choices_bound x i
  have hy := choices_bound y i
  exact abs_le.mpr (by dsimp; omega)

end MirrorPeriods.Index

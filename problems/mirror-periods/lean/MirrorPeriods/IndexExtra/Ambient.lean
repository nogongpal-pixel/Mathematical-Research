module

public import MirrorPeriods.IndexExtra.CharacterImage
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Actual coordinate set, weights and the diagonal determinant
-/

@[expose] public section
namespace MirrorPeriods.Index

abbrev Isolated (n : ℕ) := Fin (if n%2 = 1 then 0 else 1)
abbrev Coord (n : ℕ) := Isolated n ⊕ Position n
abbrev Ambient (n : ℕ) := Coord n → ℂ

variable {n : ℕ}

def weight : Coord n → ℤ
  | .inl _ => U n
  | .inr i => weightAt i

def actionFactor (g : DiagonalData n) : Coord n → ℂˣ
  | .inl _ => g.1
  | .inr i => g.2 i

theorem coord_size (hn : 2 ≤ n) : Fintype.card (Coord n) = n+2 := by
  unfold Coord Isolated Position
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,add_comm,loop_variable_count hn]

theorem isolated_even (i : Isolated n) : n%2 ≠ 1 := by
  have h := i.isLt
  intro ho; simp [ho] at h

def squareSlot (he : n%2 ≠ 1) : Isolated n := ⟨0,by simp [he]⟩

theorem weightAt_pos (i : Position n) : 0 < weightAt i ∧ weightAt i < loopDegree n := by
  apply loop_weights_positive n
  unfold loopWeights
  rw [← slot_ofFn]
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem weight_pos (j : Coord n) : 0 < weight j ∧ weight j < loopDegree n := by
  cases j with
  | inl i =>
    apply weights_positive n
    simp [allWeights, isolated_even i,weight]
  | inr i => exact weightAt_pos i

theorem weight_total (n : ℕ) : ∑ j : Coord n, weight j = loopDegree n := by
  rw [Fintype.sum_sum_type]
  simp only [weight,Finset.sum_const,Finset.card_univ,weight_sum]
  unfold Isolated loopDegree multiplier row
  rw [Fintype.card_fin]
  split <;> simp [odd,even,two_mul]

theorem factor_prod (g : Diagonal n) : ∏ j, actionFactor g.val j = detChar n g := by
  rw [Fintype.prod_sum_type]
  simp only [actionFactor,Finset.prod_const,Finset.card_univ]
  change g.val.1 ^ Fintype.card (Isolated n) * _ = g.val.1 * _
  unfold Isolated
  rw [Fintype.card_fin]
  split
  · rename_i ho
    rw [no_square ho g, one_pow]
  rw [pow_one]

def scaleFactor (z : ℂˣ) (j : Coord n) := z ^ weight j

noncomputable def actionMatrix (f : Coord n → ℂˣ) :=
  Matrix.diagonal (fun i => (f i:ℂ))

noncomputable def translate (f : Coord n → ℂˣ) (x : Ambient n) : Ambient n :=
  fun i => (f i:ℂ) * x i

theorem action_det (f : Coord n → ℂˣ) : (actionMatrix f).det = ((∏ i, f i : ℂˣ):ℂ) := by
  rw [actionMatrix,Matrix.det_diagonal,Units.coe_prod]

theorem diagonal_det (g : Diagonal n) :
    (actionMatrix (actionFactor g.val)).det = (chi n (project n g):ℂ) := by
  rw [action_det, factor_prod, chi_project]

theorem scale_det (n : ℕ) (z : ℂˣ) :
    (actionMatrix (scaleFactor (n := n) z)).det = (z^loopDegree n : ℂˣ) := by
  rw [action_det]; unfold scaleFactor; rw [prod_powers,weight_total]

theorem translate_ne (f : Coord n → ℂˣ) {x : Ambient n} (hx : x ≠ 0) : translate f x ≠ 0 := by
  intro h
  apply hx
  ext i
  have h1 := congrFun h i
  simpa [translate] using h1

/-- Position of b′ₙ in loop order. -/
def pairedSlot (n : ℕ) : Position n :=
  ⟨(exponents n).length, by simp [loop]⟩

theorem weight_paired (n : ℕ) : weightAt (pairedSlot n) = 1 := by
  change endpoint ((loop n).take (exponents n).length) _ _ = 1
  rw [loop,List.take_left,paired_endpoint]

theorem distinct_slots (n : ℕ) : pairedSlot n ≠ finalSlot n := by
  intro he
  have h := finalSlot_end n
  rw [← he] at h
  change (exponents n).length + 1 = _ at h
  simp [loop] at h

/-- Deleting any one coordinate leaves a weight one. -/
theorem primitive_off (i : Coord n) : ∃ j : Coord n, j ≠ i ∧ weight j = 1 := by
  by_cases h : Sum.inr (pairedSlot n) = i
  · refine ⟨.inr (finalSlot n),?_,weight_last n⟩
    rw [← h]
    exact fun he => distinct_slots n (Sum.inr.inj he.symm)
  exact ⟨.inr (pairedSlot n),h,weight_paired n⟩

end MirrorPeriods.Index

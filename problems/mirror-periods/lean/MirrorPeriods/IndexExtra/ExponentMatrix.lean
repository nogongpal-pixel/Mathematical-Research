module

public import MirrorPeriods.IndexExtra.PolynomialAction
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The monomial exponent matrix and its inverse transpose
-/

@[expose] public section
namespace MirrorPeriods.Index

open Matrix Finset

variable {n : ℕ}

/-- Monomial exponents, with the isolated square present only in even dimension. -/
def exponentMatrix (n : ℕ) : Matrix (Coord n) (Coord n) ℚ :=
  Matrix.of fun a b => match a with
    | .inl s => if b = .inl s then 2 else 0
    | .inr i => (if b = .inr i then (beta i:ℚ) else 0) +
      (if b = .inr (arrowTarget i) then 1 else 0)

theorem exponent_square (v : Coord n → ℚ) (s : Isolated n) :
    (exponentMatrix n).mulVec v (.inl s) = 2*v (.inl s) := by
  simp [mulVec,dotProduct,exponentMatrix]

theorem exponent_loop (v : Coord n → ℚ) (i : Position n) :
    (exponentMatrix n).mulVec v (.inr i) = beta i*v (.inr i)+v (.inr (arrowTarget i)) := by
  simp [mulVec,dotProduct,exponentMatrix,add_mul,sum_add_distrib]

theorem exponent_kernel {v : Coord n → ℚ} (h : (exponentMatrix n).mulVec v = 0) :
    v = 0 := by
  funext j
  rcases j with s|i
  · have hs := congrFun h (.inl s)
    rw [exponent_square,Pi.zero_apply] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by norm_num)
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun j => |v (.inr j)|) ⟨i,mem_univ _⟩
  have h0 := congrFun h (.inr k)
  rw [exponent_loop,Pi.zero_apply] at h0
  have hb : (2:ℚ) ≤ beta k := by exact_mod_cast beta_large k
  have hm := hk (arrowTarget k) (mem_univ _)
  rw [eq_neg_of_add_eq_zero_right h0,abs_neg,abs_mul,abs_of_nonneg (by linarith : (0:ℚ) ≤ beta k)] at hm
  change v (.inr i) = 0
  apply abs_nonpos_iff.mp
  nlinarith [abs_nonneg (v (.inr k)), hk i (mem_univ _)]

theorem exponent_unit (n : ℕ) : IsUnit (exponentMatrix n) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y h
  apply sub_eq_zero.mp
  apply exponent_kernel
  rw [mulVec_sub,h,sub_self]

theorem transpose_square (v : Coord n → ℚ) (s : Isolated n) :
    (exponentMatrix n)ᵀ.mulVec v (.inl s) = 2*v (.inl s) := by
  simp only [mulVec,dotProduct,transpose_apply,Fintype.sum_sum_type,exponentMatrix,Matrix.of_apply]
  simp

theorem transpose_loop (v : Coord n → ℚ) (i : Position n) :
    let j := arrowTarget i
    (exponentMatrix n)ᵀ.mulVec v (.inr j) = beta j*v (.inr j)+v (.inr i) := by
  simp only [mulVec,dotProduct,transpose_apply,Fintype.sum_sum_type,exponentMatrix,Matrix.of_apply]
  simp [add_mul,sum_add_distrib,target_injective.eq_iff]

def mirrorAt : Coord n → ℚ
  | .inl _ => 1/2
  | .inr i => F ((loop n).drop (i.val+1)) (root n)

theorem mirror_last (n : ℕ) : mirrorAt (.inr (finalSlot n)) = root n := by
  simp [mirrorAt,finalSlot_end,F]

theorem mirror_equation (hn : 2 ≤ n) (i : Position n) :
    mirrorAt (.inr i) =
      1 - beta (arrowTarget i) * mirrorAt (.inr (arrowTarget i)) := by
  have he : mirrorAt (.inr i) = F ((loop n).drop (arrowTarget i).val) (root n) := by
    rw [mirrorAt,arrowTarget]
    split
    · rfl
    rename_i hi
    rw [show i.val+1 = (loop n).length by omega,List.drop_length]
    exact ((loop_iff hn _).mpr rfl).symm
  rw [he,List.drop_eq_getElem_cons (arrowTarget i).isLt,F]
  rfl

theorem mirror_system (hn : 2 ≤ n) : (exponentMatrix n)ᵀ.mulVec mirrorAt = 1 := by
  funext j
  rcases j with s|i
  · rw [transpose_square,mirrorAt,Pi.one_apply]; norm_num
  obtain ⟨p,rfl⟩ := Finite.surjective_of_injective (target_injective (n:=n)) i
  rw [transpose_loop,mirror_equation hn p,Pi.one_apply]; ring

theorem inverse_transpose (hn : 2 ≤ n) :
    (mirrorAt (n := n)) = ((exponentMatrix n)ᵀ)⁻¹.mulVec 1 := by
  have hu := (isUnit_transpose _).mpr (exponent_unit n)
  rw [← mirror_system hn,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),one_mulVec]

theorem weight_system (n : ℕ) :
    (exponentMatrix n).mulVec (fun i => (weight i : ℚ)/loopDegree n) = 1 := by
  have hd : (loopDegree n:ℚ) ≠ 0 := by exact_mod_cast (degree_pos n).ne'
  funext j
  rcases j with s|i
  · rw [exponent_square,weight,← mul_div_assoc,Pi.one_apply,div_eq_iff hd,one_mul]
    exact_mod_cast (show (2:ℤ)*U n = loopDegree n by rw [loopDegree,multiplier_even (isolated_even s)])
  rw [exponent_loop,weight,weight,← mul_div_assoc,← add_div,Pi.one_apply,div_eq_iff hd,one_mul]
  exact_mod_cast weight_equation i

theorem inverse_weights (n : ℕ) :
    (exponentMatrix n)⁻¹.mulVec 1 = fun i => (weight i : ℚ)/loopDegree n := by
  rw [← weight_system n,mulVec_mulVec,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp
    (exponent_unit n)),one_mulVec]

theorem suffix_mem_charges (a : List ℤ) (q : ℚ) (j : ℕ) :
    F (a.drop j) q ∈ charges a q := by
  induction a generalizing j with
  | nil => simp [charges,F]
  | cons b a ih =>
    cases j
    · exact mem_F _ _
    exact List.mem_cons_of_mem _ (ih _)

theorem matrix_clearing (hn : 2 ≤ n) (k : ℤ) :
    (∀ j : Coord n, ∃ a : ℤ, (k:ℚ)*mirrorAt j = a) ↔ Clears k (mirrorCharges n) := by
  constructor
  · intro h
    have hm := h (.inr (finalSlot n))
    rw [mirror_last] at hm
    exact (mirror_order hn _).mpr ((loop_order hn _ ((loop_iff hn _).mpr rfl) _).mp
      ((clears_iff _ _ _).mpr hm))
  intro h j
  apply h
  rw [mirrorCharges]
  rcases j with s|i
  · simp [isolated_even s,mirrorAt]
  split <;> simp [mirrorAt,suffix_mem_charges]

end MirrorPeriods.Index

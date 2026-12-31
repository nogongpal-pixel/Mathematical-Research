module

public import MirrorPeriods.IndexExtra.Differential

/-!
# The weighted hypersurface is nonsingular on the punctured cone
-/

@[expose] public section
namespace MirrorPeriods.Index

open Finset

variable {n : ℕ} {x : Ambient n}

noncomputable def axis (i : Coord n) : Ambient n := Pi.single i (1:ℂ)

theorem derivative_square (x : Ambient n) (s : Isolated n) :
    differential x (axis (.inl s)) = 2*x (.inl s) := by
  rw [differential_apply,Fintype.sum_sum_type]
  simp [isolated_term,body_term,axis,Pi.single_apply]

theorem derivative_loop (x : Ambient n) (i : Position n) :
    let j := arrowTarget i
    differential x (axis (.inr j)) =
      x (.inr i)^exponentAt i + x (.inr (arrowTarget j)) *
      ((exponentAt j:ℂ) * x (.inr j)^(exponentAt j-1)) := by
  dsimp only
  rw [differential_apply,Fintype.sum_sum_type]
  simp [isolated_term,body_term,axis,Pi.single_apply,target_injective.eq_iff,sum_add_distrib]

theorem singular_equation (h : differential x = 0) (i : Position n) :
    termAt x (.inr i) =
      -(exponentAt (arrowTarget i):ℂ) * termAt x (.inr (arrowTarget i)) := by
  have hu := derivative_loop x i
  dsimp only at hu
  rw [h,zero_apply] at hu
  simp only [termAt]
  generalize hj : arrowTarget i = j at *
  linear_combination -x (.inr j) * hu -
    x (.inr (arrowTarget j))*(exponentAt j:ℂ)*exponent_factor j (x (.inr j))

/-- At a critical point every monomial is zero. Indeed a largest one in modulus
would force a predecessor at least twice as large. -/
theorem singular_zero_terms (h : differential x = 0) (i : Position n) :
    termAt x (.inr i) = 0 := by
  let f (j : Position n) := ‖termAt x (.inr j)‖
  obtain ⟨j,_,hj⟩ := exists_max_image univ f ⟨i,mem_univ _⟩
  obtain ⟨k,hk⟩ := predecessor j
  have hm := hj k (mem_univ _)
  dsimp only [f] at hm
  rw [singular_equation h k,hk,norm_mul,norm_neg,Complex.norm_natCast] at hm
  have he : (2:ℝ) ≤ exponentAt j := by exact_mod_cast exponent_large j
  have hi := hj i (mem_univ _)
  dsimp only [f] at hi
  apply norm_le_zero_iff.mp
  nlinarith [norm_nonneg (termAt x (.inr j))]

theorem critical_origin (h : differential x = 0) : x = 0 := by
  funext a
  rcases a with s|i
  · have hs := derivative_square x s
    rw [h,zero_apply] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (by norm_num)
  by_contra hi
  have hx : x (.inr i)^exponentAt i ≠ 0 := pow_ne_zero _ hi
  have hz := singular_zero_terms h i
  rw [termAt] at hz
  have ht := (mul_eq_zero.mp hz).resolve_left hx
  have hu := derivative_loop x i
  dsimp only at hu
  have he : exponentAt (arrowTarget i)-1 ≠ 0 := by
    have := exponent_large (arrowTarget i); omega
  rw [h,zero_apply,ht,zero_pow he,mul_zero,mul_zero,add_zero] at hu
  exact hx hu.symm

theorem quasi_smooth (x : Cone n) : differential x.coord ≠ 0 :=
  fun h => x.nonzero (critical_origin h)

theorem exists_normal (x : Cone n) : ∃ v, differential x.coord v = 1 := by
  obtain ⟨v,hv⟩ : ∃ v, differential x.coord v ≠ 0 := by
    by_contra! h
    exact quasi_smooth x (ContinuousLinearMap.ext h)
  refine ⟨(differential x.coord v)⁻¹ • v,?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]

end MirrorPeriods.Index

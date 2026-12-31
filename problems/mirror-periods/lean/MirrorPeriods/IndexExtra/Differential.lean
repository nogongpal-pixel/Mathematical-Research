module

public import MirrorPeriods.IndexExtra.Cone
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The differential of the weighted polynomial over the complex numbers
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

noncomputable def differential (x : Ambient n) := fderiv ℂ potential x

noncomputable def coordMap (j : Coord n) : Ambient n →L[ℂ] ℂ :=
  ContinuousLinearMap.proj j

noncomputable def termLinear (x : Ambient n) : Coord n → (Ambient n →L[ℂ] ℂ)
  | .inl s => (2 • x (.inl s) ^ (2-1)) • coordMap (.inl s)
  | .inr i => x (.inr i)^exponentAt i • coordMap (.inr (arrowTarget i)) +
      x (.inr (arrowTarget i)) •
        ((exponentAt i • x (.inr i)^(exponentAt i-1)) • coordMap (.inr i))

theorem term_deriv (x : Ambient n) (j : Coord n) :
    HasFDerivAt (fun y => termAt y j) (termLinear x j) x := by
  rcases j with s|i
  · exact (hasFDerivAt_apply (𝕜 := ℂ) (.inl s) x).pow 2
  exact ((hasFDerivAt_apply (𝕜 := ℂ) (.inr i) x).pow (exponentAt i)).mul
    (hasFDerivAt_apply (𝕜 := ℂ) (.inr (arrowTarget i)) x)

theorem potential_hasDeriv (x : Ambient n) :
    HasFDerivAt potential (∑ j, termLinear x j) x := by
  exact HasFDerivAt.fun_sum (A := fun j y => termAt y j) (fun j _ => term_deriv x j)

theorem differential_apply (x v : Ambient n) :
    differential x v = ∑ j, termLinear x j v := by
  rw [differential,(potential_hasDeriv x).fderiv,sum_apply]

theorem differential_hasDeriv (x : Ambient n) : HasFDerivAt potential (differential x) x := by
  rw [differential,(potential_hasDeriv x).fderiv]
  exact potential_hasDeriv x

theorem isolated_term (x v : Ambient n) (s : Isolated n) :
    termLinear x (.inl s) v = 2*x (.inl s)*v (.inl s) := by
  simp [termLinear,coordMap,nsmul_eq_mul]

theorem body_term (x v : Ambient n) (i : Position n) :
    termLinear x (.inr i) v =
      x (.inr i)^exponentAt i * v (.inr (arrowTarget i)) +
      x (.inr (arrowTarget i)) * ((exponentAt i:ℂ) * x (.inr i)^(exponentAt i-1) * v (.inr i)) := by
  simp [termLinear,coordMap,nsmul_eq_mul]

noncomputable def linearTranslate (f : Coord n → ℂˣ) : Ambient n →L[ℂ] Ambient n :=
  ContinuousLinearMap.pi (fun i => (f i:ℂ) • coordMap i)

theorem linearTranslate_apply (f : Coord n → ℂˣ) (x : Ambient n) :
    linearTranslate f x = translate f x := rfl

theorem Homogeneous.derivative {f : Coord n → ℂˣ} {c : ℂˣ} (h : Homogeneous f c)
    (x v : Ambient n) :
    differential (translate f x) (translate f v) = (c:ℂ) * differential x v := by
  have he : MirrorPeriods.Index.potential ∘ linearTranslate f =
      fun y => (c:ℂ) * MirrorPeriods.Index.potential y := funext h.potential
  have hc := (differential_hasDeriv (linearTranslate f x)).comp x
    (linearTranslate f).hasFDerivAt
  rw [he] at hc
  have hh := hc.unique ((differential_hasDeriv x).const_mul (c:ℂ))
  exact congrArg (fun F : Ambient n →L[ℂ] ℂ => F v) hh

/-- Tangent vector to the weighted scaling orbit. -/
noncomputable def eulerVector (x : Ambient n) : Ambient n :=
  fun i => (weight i:ℂ)*x i

theorem exponent_factor (i : Position n) (x : ℂ) :
    x^(exponentAt i-1) * x = x^exponentAt i := by
  rw [← pow_succ, Nat.sub_add_cancel (le_trans (by decide) (exponent_large i))]

theorem euler_term (x : Ambient n) (j : Coord n) :
    termLinear x j (eulerVector x) = (loopDegree n:ℂ)*termAt x j := by
  rcases j with s|i
  · rw [isolated_term,loopDegree,multiplier_even (isolated_even s)]
    simp only [termAt,eulerVector,weight,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [body_term,← weight_equation i,← exponent_int i]
  simp only [termAt,eulerVector,weight,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  linear_combination (exponentAt i:ℂ) * (weightAt i:ℂ) * x (.inr (arrowTarget i)) *
    exponent_factor i (x (.inr i))

theorem weighted_euler (x : Ambient n) :
    differential x (eulerVector x) = (loopDegree n:ℂ)*potential x := by
  simp only [differential_apply,euler_term,potential,Finset.mul_sum]

theorem euler_tangent (x : Cone n) : differential x.coord (eulerVector x.coord) = 0 := by
  rw [weighted_euler,x.equation,mul_zero]

theorem euler_nonzero (x : Cone n) : eulerVector x.coord ≠ 0 := by
  intro h
  apply x.nonzero
  funext i
  have ht := congrFun h i
  have hw : (weight i:ℂ) ≠ 0 := by exact_mod_cast (weight_pos i).1.ne'
  exact (mul_eq_zero.mp ht).resolve_left hw

theorem euler_translate (f : Coord n → ℂˣ) (x : Ambient n) :
    eulerVector (translate f x) = translate f (eulerVector x) := by
  funext j
  simp only [eulerVector,translate,mul_left_comm]

end MirrorPeriods.Index

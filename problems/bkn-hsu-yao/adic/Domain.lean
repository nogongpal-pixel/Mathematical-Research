/- Model ID: GPT-6 (exact ID unavailable) -/
import AlgebraPoints
noncomputable section
namespace BKN.Five
open Matrix Polynomial
open scoped MatrixGroups

private abbrev SlR (R : Type) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R

private def upR {R : Type} [CommRing R] (t : R) : SlR R :=
  ⟨!![1,t;0,1], by simp [det_fin_two_of]⟩

private def loR {R : Type} [CommRing R] (t : R) : SlR R :=
  ⟨!![1,0;t,1], by simp [det_fin_two_of]⟩

private def atValue (t : F) : SlR F[X] →* SL :=
  SpecialLinearGroup.map (evalRingHom t)

private lemma atUp (t : F) (x : F[X]) :
    atValue t (upR x) = upR (x.eval t) := by
  simp [atValue, SpecialLinearGroup.ext_iff, Fin.forall_fin_two, upR]

private lemma atLo (t : F) (x : F[X]) :
    atValue t (loR x) = loR (x.eval t) := by
  simp [atValue, SpecialLinearGroup.ext_iff, Fin.forall_fin_two, loR]

private lemma pivotPath (g : SL) (hc : g 1 0 ≠ 0) :
    ∃ A : SlR F[X], atValue 0 A = 1 ∧ atValue 1 A = g := by
  let a := ((g 0 0 - 1) / g 1 0)
  let b := g 1 0
  let c := ((g 1 1 - 1) / g 1 0)
  refine ⟨upR (X * C a) * loR (X * C b) * upR (X * C c), ?_, ?_⟩
  · simp only [map_mul,atUp,atLo,eval_mul,eval_X,eval_C,zero_mul]
    simp [SpecialLinearGroup.ext_iff, upR, loR, Fin.forall_fin_two]
  · have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [det_fin_two] using g.det_coe
    simp only [map_mul,atUp,atLo,eval_mul,eval_X,eval_C,one_mul]
    simp [SpecialLinearGroup.ext_iff, Fin.forall_fin_two, loR, upR, a, b, c,
      div_mul_cancel₀ _ hc, mul_div_cancel₀ _ hc]
    field_simp
    linear_combination hd

private lemma identityPath (g : SL) :
    ∃ A : SlR F[X], atValue 0 A = 1 ∧ atValue 1 A = g := by
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := fun h0 =>
      one_ne_zero (α := F) (by simpa only [det_fin_two, hc, h0, zero_mul, mul_zero, sub_zero] using g.det_coe.symm)
    have hp : (loR (1:F) * g : SL) 1 0 ≠ 0 := by
      simpa [loR, Matrix.mul_apply, Fin.sum_univ_two, hc] using ha
    obtain ⟨A,h0,h1⟩ := pivotPath _ hp
    refine ⟨(loR X)⁻¹ * A, ?_, ?_⟩
    · have hl : loR (0:F) = 1 := by simp [SpecialLinearGroup.ext_iff, Fin.forall_fin_two, loR]
      rw [map_mul,map_inv,atLo,eval_X,hl,h0,inv_one,one_mul]
    · rw [map_mul,map_inv,atLo,eval_X,h1,inv_mul_cancel_left]
  · exact pivotPath g hc

private lemma matrixPath (A B : SL) :
    ∃ H : SlR F[X], atValue 0 H = A ∧ atValue 1 H = B := by
  obtain ⟨H,h0,h1⟩ := identityPath (A⁻¹ * B)
  have hconst (t : F) : atValue t (SpecialLinearGroup.map C A) = A :=
    SpecialLinearGroup.ext _ _ fun _ _ => eval_C
  exact ⟨SpecialLinearGroup.map C A * H,by rw [map_mul,h0,hconst,mul_one],
    by rw [map_mul,h1,hconst,mul_inv_cancel_left]⟩

private def curve (z : F[X]) (A B : SlR F[X]) (t : F) (h : z.eval t ≠ 0) : G :=
  (Units.mk0 (z.eval t) h, atValue t A, atValue t B)

private lemma curvePoly (z : F[X]) (A B : SlR F[X]) {f : G → F}
    (h : Generated GroupCoordinate f) :
    ∃ (P : F[X]) (n : ℕ), ∀ (t : F) (ht : z.eval t ≠ 0),
      P.eval t = f (curve z A B t ht) * (z.eval t)^n := by
  induction h with
  | coord hc =>
    cases hc with
    | z => exact ⟨z,0,fun _ _ => by rw [pow_zero, mul_one]; rfl⟩
    | zi => exact ⟨1,1,fun t ht => by
        change eval t 1 = (z.eval t)⁻¹ * _
        rw [eval_one,pow_one,inv_mul_cancel₀ ht]⟩
    | a i => exact ⟨A i.1 i.2,0,fun _ _ => by rw [pow_zero,mul_one]; rfl⟩
    | b i => exact ⟨B i.1 i.2,0,fun _ _ => by rw [pow_zero,mul_one]; rfl⟩
  | const c => exact ⟨C c,0,fun _ _ => by rw [eval_C,pow_zero,mul_one]⟩
  | add _ _ u v =>
    obtain ⟨p,n,a⟩ := u
    obtain ⟨q,m,b⟩ := v
    refine ⟨p*z^m + q*z^n,n+m,fun t ht => ?_⟩
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,a t ht,b t ht,pow_add,add_mul]
    rw [mul_assoc,mul_assoc,mul_comm (z.eval t^m)]
  | mul _ _ u v =>
    obtain ⟨p,n,a⟩ := u
    obtain ⟨q,m,b⟩ := v
    exact ⟨p*q,n+m,fun t ht => by rw [eval_mul,a t ht,b t ht,pow_add,mul_mul_mul_comm]⟩

/-- No nonzero regular functions have disjoint nonvanishing loci.
A rational curve through the two proposed witnesses gives the contradiction. -/
theorem regularDomain : IsDomain regularRing := by
  refine @NoZeroDivisors.to_isDomain regularRing _ _ ⟨?_⟩
  intro u v huv
  by_contra! h
  have nonempty' (w : regularRing) (hw : w ≠ 0) : ∃ x, w.val x ≠ 0 := by
    by_contra! h'
    exact hw (Subtype.ext (funext h'))
  obtain ⟨x,hx⟩ := nonempty' u h.1
  obtain ⟨y,hy⟩ := nonempty' v h.2
  let z : F[X] := C (x.1:F) + X * C ((y.1:F) - (x.1:F))
  have hxz : z.eval 0 = (x.1:F) := by simp [z]
  have hyz : z.eval 1 = (y.1:F) := by simp [z]
  have hn : z.eval 0 ≠ 0 := hxz.trans_ne x.1.ne_zero
  have hm : z.eval 1 ≠ 0 := hyz.trans_ne y.1.ne_zero
  obtain ⟨A,ha,ha'⟩ := matrixPath x.2.1 y.2.1
  obtain ⟨B,hb,hb'⟩ := matrixPath x.2.2 y.2.2
  have h0 : curve z A B 0 hn = x := Prod.ext (Units.ext hxz) (Prod.ext ha hb)
  have h1 : curve z A B 1 hm = y := Prod.ext (Units.ext hyz) (Prod.ext ha' hb')
  obtain ⟨p,n,a⟩ := curvePoly z A B u.property
  obtain ⟨q,m,b⟩ := curvePoly z A B v.property
  have hz : z ≠ 0 := fun e => hn (by rw [e,eval_zero])
  have hp : p ≠ 0 := by
    intro e
    have h' := a 0 hn
    rw [e,eval_zero,h0] at h'
    exact mul_ne_zero hx (pow_ne_zero n hn) h'.symm
  have hq : q ≠ 0 := by
    intro e
    have h' := b 1 hm
    rw [e,eval_zero,h1] at h'
    exact mul_ne_zero hy (pow_ne_zero m hm) h'.symm
  apply mul_ne_zero (mul_ne_zero hp hq) hz
  refine Polynomial.funext fun t => ?_
  rw [eval_mul,eval_mul,eval_zero]
  by_cases ht : z.eval t = 0
  · exact mul_eq_zero_of_right _ ht
  · have he : u.val (curve z A B t ht) * v.val (curve z A B t ht) = 0 :=
      congrFun (congrArg Subtype.val huv) _
    rw [a t ht,b t ht,mul_mul_mul_comm,he,zero_mul,zero_mul]

end BKN.Five
#print axioms BKN.Five.regularDomain

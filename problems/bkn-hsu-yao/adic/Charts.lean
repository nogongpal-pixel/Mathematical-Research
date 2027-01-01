/- Model ID: GPT-6 (exact ID unavailable) -/
import Domain
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.AsSubring
noncomputable section
namespace BKN.Five
open scoped nonZeroDivisors
attribute [local instance] regularDomain

private def denominators {B K : Type} [CommRing B] [Field K] [Algebra B K]
    (x : K) : Ideal B where
  carrier := {b | ∃ a, x * algebraMap B K b = algebraMap B K a}
  zero_mem' := ⟨0, by rw [map_zero,mul_zero]⟩
  add_mem' := by
    rintro b c ⟨a,ha⟩ ⟨d,hd⟩
    exact ⟨a+d,by rw [map_add,mul_add,ha,hd,map_add]⟩
  smul_mem' := by
    rintro c b ⟨a,ha⟩
    exact ⟨a*c, by rw [smul_eq_mul,map_mul,mul_comm (algebraMap B K c),←mul_assoc,ha,map_mul]⟩

private theorem chart_local {B : Type} [CommRing B] [IsDomain B] [Algebra F B]
    (A : Subalgebra F B) (t : A) (ht : t.val ≠ 0)
    (hB : ∀ b : B, ∃ n : ℕ, b * t.val^n ∈ A)
    (T : Type) [CommRing T] [Algebra B T] [IsLocalization.Away t.val T]
     : IsLocalization.Away t T := by
  have h (a : A) : algebraMap A T a = algebraMap B T a.val :=
    IsScalarTower.algebraMap_apply A B T a
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · rw [h]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro x
    obtain ⟨m,b,e⟩ := IsLocalization.Away.surj t.val x
    obtain ⟨n,hn⟩ := hB b
    refine ⟨m+n, ⟨_,hn⟩,?_⟩
    rw [h,h,pow_add,←mul_assoc,e]
    exact (map_mul (algebraMap B T) b (t.val ^ n) |>.trans
      (congrArg _ (map_pow (algebraMap B T) t.val n))).symm
  · intro a b e
    rw [h,h] at e
    have hab : a = b := Subtype.ext <| IsLocalization.injective T
      (powers_le_nonZeroDivisors_of_noZeroDivisors ht) e
    exact ⟨0,by rw [hab]⟩

private theorem local_denominator {B K : Type} [CommRing B] [IsDomain B] [Algebra F B]
    [Field K] [Algebra B K] [IsFractionRing B K]
    (A : Subalgebra F B) [IsIntegrallyClosed A] (t : A) (ht : t.val ≠ 0)
    (hB : ∀ b : B, ∃ n : ℕ, b * t.val^n ∈ A)
    (x : K) (hx : IsIntegral B x) : t.val ∈ (denominators (B := B) x).radical := by
  let T := Localization.subalgebra K (Submonoid.powers t.val)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  haveI := chart_local A t ht hB T
  haveI := isIntegrallyClosed_of_isLocalization T (Submonoid.powers t)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show t ≠ 0 from fun h => ht (h ▸ rfl)))
  obtain ⟨z,hz⟩ := (isIntegrallyClosed_iff K).mp ‹IsIntegrallyClosed T›
    (show IsIntegral T x from hx.tower_top)
  obtain ⟨n,b,h⟩ := IsLocalization.Away.surj t.val z
  refine ⟨n,b,?_⟩
  have e := congrArg (algebraMap T K) h
  rw [map_mul,map_pow,hz,←IsScalarTower.algebraMap_apply B T K,
    ←IsScalarTower.algebraMap_apply B T K] at e
  rw [map_pow]
  exact e

open MvPolynomial

private def zVar : regularRing := projectedZ.val
private def aVar (i j : Fin 2) : regularRing :=
  ⟨fun g => g.2.1 i j,Generated.coord (GroupCoordinate.a (i,j))⟩
private def bVar (i j : Fin 2) : regularRing :=
  ⟨fun g => g.2.2 i j,Generated.coord (GroupCoordinate.b (i,j))⟩

private def chartVars (i j : Fin 2) : Fin 7 → regularRing :=
  ![zVar, aVar 0 0, aVar 0 1, aVar 1 i, bVar 0 0, bVar 0 1, bVar 1 j]
private def chartMap (i j : Fin 2) : MvPolynomial (Fin 7) F →ₐ[F] regularRing :=
  MvPolynomial.aeval (chartVars i j)

private lemma prescribed (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin 2) :
    ∃ A : SL, A 0 0 = a ∧ A 0 1 = b ∧ A 1 i = c := by
  fin_cases i
  · refine ⟨⟨!![a,b;c,(1+b*c)/a],?_⟩,rfl,rfl,rfl⟩
    simp [Matrix.det_fin_two_of, mul_div_cancel₀ _ ha]
  · refine ⟨⟨!![a,b;(a*c-1)/b,c],?_⟩,rfl,rfl,rfl⟩
    simp [Matrix.det_fin_two_of, mul_div_cancel₀ _ hb]

private lemma chart_surj (i j : Fin 2) (x : Fin 7 → F) (hx : ∀ k, x k ≠ 0) :
    ∃ g, ∀ k, regularEval g (chartVars i j k) = x k := by
  obtain ⟨A,ha,hb,hc⟩ := prescribed (x 1) (x 2) (x 3) (hx _) (hx _) i
  obtain ⟨B,hd,he,hf⟩ := prescribed (x 4) (x 5) (x 6) (hx _) (hx _) j
  refine ⟨(Units.mk0 (x 0) (hx 0),A,B),fun k => ?_⟩
  fin_cases k
  · rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

private lemma chart_inj (i j : Fin 2) : Function.Injective (chartMap i j) := by
  intro p q e
  refine MvPolynomial.funext_set (fun _ => {x : F | x ≠ 0})
    (fun _ => (Set.finite_singleton (0:F)).infinite_compl) ?_
  intro x hx
  obtain ⟨g,hg⟩ := chart_surj i j x (fun k => hx k (Set.mem_univ _))
  have hcomp : (regularEval g).comp (chartMap i j) = MvPolynomial.aeval x := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply,chartMap,aeval_X,aeval_X]
    exact hg k
  change MvPolynomial.aeval x p = MvPolynomial.aeval x q
  rw [←hcomp,AlgHom.comp_apply,AlgHom.comp_apply,e]

private lemma aDet :
    aVar 0 0 * aVar 1 1 - aVar 0 1 * aVar 1 0 = 1 := by
  apply Subtype.ext
  funext g
  have h := g.2.1.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

private lemma bDet :
    bVar 0 0 * bVar 1 1 - bVar 0 1 * bVar 1 0 = 1 := by
  apply Subtype.ext
  funext g
  have h := g.2.2.det_coe
  rw [Matrix.det_fin_two] at h
  exact h

private lemma matrix_clear {B : Type} [CommRing B] [Algebra F B] (A : Subalgebra F B)
    (u : Fin 2 → Fin 2 → B) (i : Fin 2)
    (h : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1)
    (ha : u 0 0 ∈ A) (hb : u 0 1 ∈ A) (hc : u 1 i ∈ A)
    (k l : Fin 2) : u 0 i * u k l ∈ A := by
  have ha' : u 0 i ∈ A := by fin_cases i <;> assumption
  have hb' : u 0 l ∈ A := by fin_cases l <;> assumption
  fin_cases k
  · exact A.mul_mem ha' hb'
  · fin_cases i <;> fin_cases l
    · exact A.mul_mem ha hc
    · change u 0 0 * u 1 1 ∈ A
      rw [sub_eq_iff_eq_add.mp h]
      exact A.add_mem A.one_mem (A.mul_mem hb hc)
    · change u 0 1 * u 1 0 ∈ A
      have e : u 0 1 * u 1 0 = u 0 0 * u 1 1 - 1 := by rw [sub_eq_iff_eq_add.mp h,add_sub_cancel_left]
      rw [e]
      exact A.sub_mem (A.mul_mem ha hc) A.one_mem
    · exact A.mul_mem hb hc

private lemma gen_clear (A : Subalgebra F regularRing) (t : regularRing) (ht : t ∈ A)
    (hd : ∀ u, ∀ h : GroupCoordinate u, t * (⟨u,Generated.coord h⟩ : regularRing) ∈ A)
    {f : G → F} (hf : Generated GroupCoordinate f) :
    ∃ n : ℕ, (⟨f,hf⟩ : regularRing) * t^n ∈ A := by
  induction hf with
  | coord hc =>
    refine ⟨1,?_⟩
    rw [pow_one,mul_comm]
    exact hd _ hc
  | const a =>
    refine ⟨0,?_⟩
    rw [pow_zero,mul_one]
    exact A.algebraMap_mem a
  | @add f g hf hg u v =>
    obtain ⟨n,hn⟩ := u
    obtain ⟨m,hm⟩ := v
    refine ⟨n+m,?_⟩
    change ((⟨f,hf⟩ : regularRing) + (⟨g,hg⟩ : regularRing)) * t^(n+m) ∈ A
    rw [add_mul,pow_add,←mul_assoc,mul_comm (t^n),←mul_assoc]
    exact A.add_mem (A.mul_mem hn (A.pow_mem ht m)) (A.mul_mem hm (A.pow_mem ht n))
  | @mul f g hf hg u v =>
    obtain ⟨n,hn⟩ := u
    obtain ⟨m,hm⟩ := v
    refine ⟨n+m,?_⟩
    change ((⟨f,hf⟩ : regularRing) * (⟨g,hg⟩ : regularRing)) * t^(n+m) ∈ A
    rw [pow_add,mul_mul_mul_comm]
    exact A.mul_mem hn hm

private lemma chart_result (i j : Fin 2) (x : FractionRing regularRing)
    (hx : IsIntegral regularRing x) :
    zVar * (aVar 0 i * bVar 0 j) ∈ (denominators (B := regularRing) x).radical := by
  let A := (chartMap i j).range
  haveI : IsIntegrallyClosed A :=
    IsIntegrallyClosed.of_equiv (AlgEquiv.ofInjective _ (chart_inj i j)).toRingEquiv
  have hm (k) : chartVars i j k ∈ A := ⟨X k,aeval_X _ _⟩
  have ha (l : Fin 2) : aVar 0 l ∈ A := by
    fin_cases l
    · exact hm 1
    · exact hm 2
  have hb (l : Fin 2) : bVar 0 l ∈ A := by
    fin_cases l
    · exact hm 4
    · exact hm 5
  have hz : zVar ∈ A := hm 0
  have hz0 : zVar ≠ 0 := fun h => (1 : Fˣ).ne_zero (congrFun (congrArg Subtype.val h) (1:G))
  have hne (k : Fin 7) : chartVars i j k ≠ 0 := by
    obtain ⟨g,hg⟩ := chart_surj i j (fun _ => 1) (fun _ => one_ne_zero)
    intro h
    have e := hg k
    rw [h,map_zero] at e
    exact zero_ne_one e
  have ha0 : aVar 0 i ≠ 0 := by
    fin_cases i
    · exact hne 1
    · exact hne 2
  have hb0 : bVar 0 j ≠ 0 := by
    fin_cases j
    · exact hne 4
    · exact hne 5
  let t : A := ⟨_,A.mul_mem hz (A.mul_mem (ha i) (hb j))⟩
  refine local_denominator A t (mul_ne_zero hz0 (mul_ne_zero ha0 hb0)) ?_ x hx
  suffices h : ∀ u, ∀ hu : GroupCoordinate u, t.val * (⟨u,Generated.coord hu⟩ : regularRing) ∈ A from
    fun b => gen_clear A _ t.property h b.property
  intro u hu
  cases hu with
  | z => exact A.mul_mem t.property hz
  | zi =>
    have he : t.val * (⟨_,Generated.coord GroupCoordinate.zi⟩ : regularRing) =
        aVar 0 i * bVar 0 j := by
      apply Subtype.ext
      funext g
      change ((g.1:F) * _) * (g.1:F)⁻¹ = _
      rw [mul_comm (g.1:F),mul_assoc,mul_inv_cancel₀ g.1.ne_zero,mul_one]
    rw [he]
    exact A.mul_mem (ha i) (hb j)
  | a k =>
    change (zVar * (aVar 0 i * bVar 0 j)) * aVar k.1 k.2 ∈ A
    rw [mul_assoc, mul_comm (aVar 0 i), mul_assoc]
    exact A.mul_mem hz <| A.mul_mem (hb j) <| matrix_clear A aVar i aDet (ha 0) (ha 1) (hm 3) _ _
  | b k =>
    change (zVar * (aVar 0 i * bVar 0 j)) * bVar k.1 k.2 ∈ A
    rw [mul_assoc,mul_assoc]
    exact A.mul_mem hz <| A.mul_mem (ha i) <| matrix_clear A bVar j bDet (hb 0) (hb 1) (hm 6) _ _

private lemma combine {B : Type} [CommRing B] (J : Ideal B)
    (u : Fin 2 → Fin 2 → B) (h : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 1)
    (c : B) (hc : ∀ i, c * u 0 i ∈ J) : c ∈ J := by
  have e := J.sub_mem (J.mul_mem_right (u 1 1) (hc 0)) (J.mul_mem_right (u 1 0) (hc 1))
  rwa [mul_assoc,mul_assoc,←mul_sub,h,mul_one] at e

/-- Normality of the group-function algebra via the four polynomial charts. -/
theorem regularClosed : IsIntegrallyClosed regularRing := by
  refine (isIntegrallyClosed_iff (FractionRing regularRing)).mpr ?_
  intro x hx
  let J := (denominators (B := regularRing) x).radical
  have hz : zVar ∈ J := by
    refine combine J aVar aDet _ fun i => combine J bVar bDet _ fun j => ?_
    rw [mul_assoc]
    exact chart_result i j x hx
  have ho : (1 : regularRing) ∈ J := by
    let w : regularRing := ⟨_,Generated.coord GroupCoordinate.zi⟩
    have he : zVar * w = 1 := Subtype.ext (funext fun g => mul_inv_cancel₀ g.1.ne_zero)
    exact he ▸ J.mul_mem_right w hz
  obtain ⟨n,a,ha⟩ := ho
  rw [one_pow,map_one,mul_one] at ha
  exact ⟨a,ha.symm⟩

end BKN.Five
#print axioms BKN.Five.regularClosed

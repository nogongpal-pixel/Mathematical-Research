module

public import MirrorPeriods.IndexExtra.GlobalCoefficients
public import MirrorPeriods.IndexExtra.QuasiSmooth
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Testing coordinate ring equality on the free open cone
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial

variable {n : ℕ}

theorem power_in_ideal (I : Ideal (ConePoly n)) (p : ConePoly n)
    (h : ∀ x : Ambient n, (∀ q ∈ I, eval x q = 0) → eval x p = 0) :
    ∃ m : ℕ, p ^ m ∈ I := by
  change p ∈ I.radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),mem_vanishingIdeal_iff]
  simpa only [mem_zeroLocus_iff,aeval_eq_eval] using h

theorem poly_vanishes (p q : ConePoly n) (h : ∀ x : Ambient n, eval x q = 0 → eval x p = 0) :
    ∃ m : ℕ, q ∣ p^m := by
  simp_rw [← Ideal.mem_span_singleton]
  exact power_in_ideal _ _ fun x hx => h x (hx q (Ideal.subset_span rfl))

theorem poly_diff (x : Ambient n) (p : ConePoly n) :
    DifferentiableAt ℂ (fun y => eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (differentiableAt_const (𝕜 := ℂ) (x := x) c)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (hasFDerivAt_apply (𝕜 := ℂ) j x).differentiableAt

theorem factors_critical {p q : ConePoly n} (he : equationPoly n = p*q) (x : Ambient n)
    (hp : eval x p = 0) (hq : eval x q = 0) : x = 0 := by
  have h : potential (n := n) = (fun y => eval y p) * fun y => eval y q := by
    funext y
    rw [← eval_equation,he,map_mul,Pi.mul_apply]
  apply critical_origin
  have hd := (poly_diff x p).hasFDerivAt.mul (poly_diff x q).hasFDerivAt
  rw [← h,hp,hq] at hd
  rw [differential,hd.fderiv]
  ext v
  simp

theorem unit_of_dvd_power {q : ConePoly n} {i : Coord n} {m : ℕ}
    (hi : ¬ X i ∣ q) (h : q ∣ X i ^ m) : IsUnit q := by
  induction m with
  | zero =>
    simpa only [pow_zero,isUnit_iff_dvd_one] using h
  | succ m ih =>
    obtain ⟨r,hr⟩ := h
    rw [pow_succ'] at hr
    obtain ⟨s,rfl⟩ := (X_dvd_mul_iff.mp (show X i ∣ q*r from ⟨_,hr.symm⟩)).resolve_left hi
    rw [mul_left_comm q] at hr
    exact ih ⟨s,mul_left_cancel₀ (X_ne_zero _) hr⟩

theorem squarefree_equation (hn : 2 ≤ n) : Squarefree (equationPoly n) := by
  rintro q ⟨p,hp⟩
  rw [mul_assoc] at hp
  let i : Coord n := .inr (firstSlot n)
  have h : ¬ X i ∣ q := fun hh => equation_free hn i (hp.symm ▸ dvd_mul_of_dvd_left hh _)
  have hr (x : Ambient n) (hx : eval x q = 0) : eval x (X i) = 0 := by
    have hq : eval x (q*p) = 0 := by
      rw [map_mul,hx,zero_mul]
    rw [eval_X,factors_critical hp x hx hq,Pi.zero_apply]
  obtain ⟨m,hm⟩ := poly_vanishes _ _ hr
  exact unit_of_dvd_power h hm

theorem cone_zero (hn : 2 ≤ n) {p : ConePoly n}
    (h : ∀ x : Ambient n, potential x = 0 → eval x p = 0) : polynomialClass n p = 0 := by
  have hh (x : Ambient n) (he : eval x (equationPoly n) = 0) : eval x p = 0 := by
    exact h x ((eval_equation x).symm.trans he)
  obtain ⟨m,hm⟩ := poly_vanishes _ _ hh
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    ((squarefree_equation hn).isRadical m p hm))

theorem open_zero (hn : 2 ≤ n) {p : ConePoly n}
    (h : ∀ x : Cone n, OffPairs x.coord → eval x.coord p = 0) : polynomialClass n p = 0 := by
  apply total_regular hn
  change totalProduct n * polynomialClass n p = totalProduct n * 0
  simp only [totalProduct,variableClass,mul_zero,← map_prod,← map_mul]
  apply cone_zero hn
  intro x hx
  rw [map_mul,map_prod]
  simp only [eval_X]
  by_cases hh : ∏ i, x i = 0
  · rw [hh,zero_mul]
  have hne (i : Coord n) : x i ≠ 0 := Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ _)
  let i : Coord n := .inr (firstSlot n)
  have hv : x ≠ 0 := fun h0 => hne i (congrFun h0 i)
  exact mul_eq_zero_of_right _ (h ⟨x,hx,hv⟩ ⟨i,fun j _ => hne j⟩)

theorem open_ext (hn : 2 ≤ n) {a b : ConeRing n}
    (h : ∀ x : Cone n, OffPairs x.coord → coneEval x a = coneEval x b) : a = b := by
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (a-b)
  change polynomialClass n p = a-b at hp
  apply sub_eq_zero.mp
  rw [← hp]
  apply open_zero hn
  intro x hx
  rw [← coneEval_poly,hp,map_sub,h x hx,sub_self]

end MirrorPeriods.Index

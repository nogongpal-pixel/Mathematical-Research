module

public import MirrorPeriods.IndexExtra.Free
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The affine cone ring and restriction to coordinate hyperplanes
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial

variable {n : ℕ}

abbrev ConePoly (n : ℕ) := MvPolynomial (Coord n) ℂ

noncomputable def monomialPoly : Coord n → ConePoly n
  | .inl s => X (.inl s) ^ 2
  | .inr i => X (.inr i)^exponentAt i * X (.inr (arrowTarget i))

noncomputable def equationPoly (n : ℕ) : ConePoly n := ∑ i, monomialPoly i

theorem eval_monomial (v : Ambient n) (i : Coord n) :
    eval v (monomialPoly i) = termAt v i := by
  rcases i with s|i <;> simp [monomialPoly,termAt]

theorem eval_equation (v : Ambient n) :
    eval v (equationPoly n) = potential v := by
  simp only [equationPoly,map_sum,eval_monomial,potential]

/-- Restriction along the coordinate hyperplane Xᵢ = 0. -/
noncomputable def eraseCoord (i : Coord n) : ConePoly n →+* ConePoly n :=
  eval₂Hom C (fun j => if j = i then 0 else X j)

theorem eraseCoord_X (i j : Coord n) :
    eraseCoord i (X j) = if j=i then 0 else X j := by
  simp [eraseCoord]

theorem eraseCoord_dvd (i : Coord n) (p : ConePoly n) : X i ∣ p - eraseCoord i p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [eraseCoord]
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [map_mul,eraseCoord_X]
    split
    · subst j; simp
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left hp _

theorem eval_vanishes {i : Coord n} {p : ConePoly n} (h : X i ∣ p)
    {v : Ambient n} (hv : v i = 0) : eval v p = 0 := by
  obtain ⟨q,rfl⟩ := h
  rw [map_mul,eval_X,hv,zero_mul]

theorem equation_free (hn : 2 ≤ n) (i : Coord n) : ¬ X i ∣ equationPoly n := by
  obtain ⟨v,hi,_,hv⟩ := no_pair_contained hn i i
  intro h
  exact hv ((eval_equation v).symm.trans (eval_vanishes h hi))

theorem restricted_free (hn : 2 ≤ n) (i j : Coord n) :
    ¬ X j ∣ eraseCoord i (equationPoly n) := by
  obtain ⟨v,hi,hj,hv⟩ := no_pair_contained hn i j
  intro h
  have he := eval_vanishes (eraseCoord_dvd i (equationPoly n)) hi
  rw [map_sub,eval_equation,eval_vanishes h hj,sub_zero] at he
  exact hv he

noncomputable def coneIdeal (n : ℕ) : Ideal (ConePoly n) := Ideal.span {equationPoly n}

abbrev ConeRing (n : ℕ) := ConePoly n ⧸ coneIdeal n

noncomputable def polynomialClass (n : ℕ) : ConePoly n →+* ConeRing n :=
  Ideal.Quotient.mk (coneIdeal n)

noncomputable def variableClass (i : Coord n) := polynomialClass n (X i)

theorem same_class {p q : ConePoly n} :
    polynomialClass n p = polynomialClass n q ↔ equationPoly n ∣ p-q := by
  exact Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem variable_regular (hn : 2 ≤ n) (i : Coord n) :
    IsLeftRegular (variableClass i) := by
  intro a b h
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  change polynomialClass n (X i) * polynomialClass n p =
    polynomialClass n (X i) * polynomialClass n q at h
  rw [← map_mul, ← map_mul, same_class,← mul_sub] at h
  obtain ⟨v,hv⟩ := h
  have he : X i ∣ equationPoly n*v := ⟨_, hv.symm⟩
  obtain ⟨u,rfl⟩ := (X_dvd_mul_iff.mp he).resolve_left (equation_free hn i)
  apply same_class.mpr
  refine ⟨u,mul_left_cancel₀ (X_ne_zero i) ?_⟩
  rw [hv,mul_left_comm]

/-- Reduction modulo Xᵢ keeps Xⱼ regular, by the coordinate-stratum test. -/
theorem cancel_pair_poly (hn : 2 ≤ n) {i j : Coord n} (hij : i ≠ j)
    {a b c : ConePoly n} (h : X j*a-X i*b = equationPoly n*c) :
    ∃ t : ConePoly n, X i ∣ a-equationPoly n*t := by
  have hk := congrArg (eraseCoord i) h
  simp only [map_sub,map_mul,eraseCoord_X,ite_eq_right hij.symm,ite_true,zero_mul,sub_zero] at hk
  have ht : X j ∣ eraseCoord i (equationPoly n) * eraseCoord i c := ⟨_,hk.symm⟩
  obtain ⟨t,ht⟩ := (X_dvd_mul_iff.mp ht).resolve_left (restricted_free hn i j)
  obtain ⟨d,hd⟩ := eraseCoord_dvd i c
  rw [ht] at hd
  have hv : X i ∣ X j*(a-equationPoly n*t) := by
    refine ⟨b + equationPoly n*d, ?_⟩
    linear_combination h + equationPoly n * hd
  exact ⟨t,(X_dvd_mul_iff.mp hv).resolve_left (fun h => hij (X_dvd_X.mp h))⟩

theorem cancel_pair (hn : 2 ≤ n) {i j : Coord n} (hij : i ≠ j)
    {u : ConeRing n} (h : variableClass i ∣ variableClass j * u) : variableClass i ∣ u := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨v,hv⟩ := h
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
  change polynomialClass n (X j)*polynomialClass n a =
    polynomialClass n (X i)*polynomialClass n b at hv
  rw [← map_mul,← map_mul,same_class] at hv
  obtain ⟨c,hc⟩ := hv
  obtain ⟨t,q,hq⟩ := cancel_pair_poly hn hij hc
  refine ⟨polynomialClass n q,?_⟩
  change polynomialClass n a = polynomialClass n (X i)*polynomialClass n q
  rw [← map_mul,same_class]
  exact ⟨t,by rw [← hq]; ring⟩

end MirrorPeriods.Index

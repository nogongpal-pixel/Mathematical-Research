import Four.GSLog
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas

/-! The cyclotomic thickening and its logarithmic parameter. -/
namespace Four.GS
noncomputable section

open Polynomial AdjoinRoot

abbrev ph (n : ℕ) := cyclotomic n ℚ
abbrev R (n : ℕ) := AdjoinRoot (ph n ^ 4)
abbrev K (n : ℕ) := AdjoinRoot (ph n)

instance ph_irred (n : ℕ) [NeZero n] : Fact (Irreducible (ph n)) :=
  ⟨cyclotomic.irreducible_rat (NeZero.pos n)⟩

/-- Reduction modulo the cyclotomic polynomial. -/
def ev (n : ℕ) : R n →+* K n :=
  (algHomOfDvd (ph n ^ 4) (ph n) (dvd_pow_self _ (by decide))).toRingHom

lemma ev_mk (n : ℕ) (p : ℚ[X]) : ev n (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ p :=
  (liftHom_mk _ _).trans (aeval_eq p)

lemma prim {n : ℕ} [NeZero n] : IsPrimitiveRoot (AdjoinRoot.root (ph n)) n := by
  apply (isRoot_cyclotomic_iff_charZero (NeZero.pos n)).mp
  rw [← map_cyclotomic n (algebraMap ℚ (K n)), IsRoot.def, ← eval₂_eq_eval_map,
    ← aeval_def, aeval_eq, mk_eq_zero]

/-- A nonzero residue lifts to a unit, by Bézout in ℚ[X]. -/
lemma unit {n : ℕ} [NeZero n] {t : R n} (h : ev n t ≠ 0) : IsUnit t := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective t
  rw [ev_mk, ne_eq, mk_eq_zero] at h
  obtain ⟨a,b,hb⟩ : IsCoprime (ph n ^ 4) f := ((ph_irred n).out.coprime_iff_not_dvd.mpr h).pow_left
  refine isUnit_of_mul_eq_one _ (AdjoinRoot.mk _ b) ?_
  have ha := congrArg (AdjoinRoot.mk (ph n ^ 4)) hb
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one, mul_comm] at ha
  exact ha

/-- The cofactor of Φₙ in Xⁿ−1 is a unit by squarefreeness. The truncated logarithm
therefore generates the kernel of reduction from the fourth power to Φₙ itself. -/
theorem coord {n : ℕ} [NeZero n] :
    ∃ x : R n, x^4 = 0 ∧ (∀ t : R n, ev n t = 0 → x ∣ t) ∧
    (AdjoinRoot.root (ph n ^ 4))^n = Jet.exp3 x := by
  obtain ⟨g, hg⟩ : ph n ∣ X^n - 1 := cyclotomic.dvd_X_pow_sub_one n ℚ
  have hs : Squarefree (X^n - 1 : ℚ[X]) := by
    simpa only [map_one] using (separable_X_pow_sub_C (n:=n) (1:ℚ) (NeZero.ne _) one_ne_zero).squarefree
  have hnd : ¬ ph n ∣ g := fun h =>
    (ph_irred n).out.not_isUnit (hs _ (hg.symm ▸ mul_dvd_mul_left (ph n) h))
  have hu : IsUnit (AdjoinRoot.mk (ph n ^ 4) g) :=
    unit ((ev_mk n g).symm ▸ mk_eq_zero.not.mpr hnd)
  have ht : (AdjoinRoot.mk (ph n ^ 4) (X ^ n - 1))^4 = 0 := by
    rw [← map_pow, mk_eq_zero]
    exact pow_dvd_pow_of_dvd (cyclotomic.dvd_X_pow_sub_one n ℚ) 4
  obtain ⟨x,hx,hdiv,hlog⟩ := log_coord _ ht
  refine ⟨x, hx, fun t he => hdiv t ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective t
    rw [ev_mk, mk_eq_zero] at he
    simpa only [hg, map_mul, mul_one] using
      mul_dvd_mul (map_dvd (AdjoinRoot.mk (ph n ^ 4)) he) (hu.dvd : AdjoinRoot.mk (ph n ^ 4) g ∣ 1)
  · simpa only [map_sub, map_one, map_pow, AdjoinRoot.mk_X, add_sub_cancel] using hlog

end
end Four.GS

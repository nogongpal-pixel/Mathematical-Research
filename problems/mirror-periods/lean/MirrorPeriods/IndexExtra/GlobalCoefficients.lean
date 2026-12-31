module

public import MirrorPeriods.IndexExtra.Localize
public import MirrorPeriods.IndexExtra.TorusPoint
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Weighted-invariant regular functions on the free open cone
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial IsLocalization Finset

variable {n : ℕ}

noncomputable def coneEval (x : Cone n) : ConeRing n →+* ℂ :=
  Ideal.Quotient.lift (coneIdeal n) (eval x.coord) (by
    intro a ha
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,eval_equation,x.equation,zero_mul]
  )

theorem coneEval_poly (x : Cone n) (p : ConePoly n) :
    coneEval x (polynomialClass n p) = eval x.coord p :=
  Ideal.Quotient.lift_mk _ _ _

theorem coneEval_variable (x : Cone n) (i : Coord n) :
    coneEval x (variableClass i) = x.coord i := by
  rw [variableClass,coneEval_poly,eval_X]

theorem coneEval_chart (x : Cone n) (i : Coord n) :
    coneEval x (chartProduct i) ≠ 0 ↔ ∀ j, j ≠ i → x.coord j ≠ 0 := by
  simp only [chartProduct,map_prod,prod_ne_zero_iff,mem_erase,mem_univ,and_true,coneEval_variable]

noncomputable def chartEval (x : Cone n) (i : Coord n) (h : ∀ j, j ≠ i → x.coord j ≠ 0) :
    OpenRing i →+* ℂ :=
  Away.lift _ (isUnit_iff_ne_zero.mpr ((coneEval_chart x i).mpr h))

theorem chartEval_class (x : Cone n) (i : Coord n) (h : ∀ j, j ≠ i → x.coord j ≠ 0)
    (a : ConeRing n) :
    chartEval x i h (algebraMap (ConeRing n) (OpenRing i) a) = coneEval x a :=
  Away.lift_eq _ (isUnit_iff_ne_zero.mpr ((coneEval_chart x i).mpr h)) _

/-- Regularity on the free open set. Values off this set are immaterial.
Regular functions on each principal open must agree as localizations. -/
def RegularCoefficient (a : Cone n → ℂ) : Prop :=
  ∃ s : RegularSection n, ∀ x i (h : ∀ j, j ≠ i → x.coord j ≠ 0),
    a x = chartEval x i h (s.localFn i)

theorem regular_polynomial (hn : 2 ≤ n) {a : Cone n → ℂ} (ha : RegularCoefficient a) :
    ∃ p : ConePoly n, ∀ x : Cone n, OffPairs x.coord → a x = eval x.coord p := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨f,hf,_⟩ := s.global hn
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective f
  refine ⟨p,?_⟩
  rintro x ⟨i,hi⟩
  rw [hs x i hi,hf i,chartEval_class,← coneEval_poly]
  rfl

theorem regular_constant (c : ℂ) : RegularCoefficient (n := n) (fun _ => c) := by
  refine ⟨restrictCone (polynomialClass n (C c)),?_⟩
  intro x i hi
  simp only [restrictCone,chartEval_class,coneEval_poly,eval_C]

theorem OffPairs.translate {v : Ambient n} (hv : OffPairs v) (f : Coord n → ℂˣ) :
    OffPairs (translate f v) := by
  obtain ⟨i,hi⟩ := hv
  exact ⟨i,fun j hj => mul_ne_zero (Units.ne_zero _) (hi j hj)⟩

theorem OffPairs.scale {x : Cone n} (hx : OffPairs x.coord) (z : ℂˣ) :
    OffPairs (z • x).coord := hx.translate (scaleFactor z)

theorem OffPairs.linear {x : Cone n} (hx : OffPairs x.coord) (g : Diagonal n) :
    OffPairs (g • x).coord := hx.translate (actionFactor g.val)

/-- Scaling extends continuously to the origin because all weights are positive. -/
noncomputable def weightedOrbit (x : Cone n) (z : ℂ) : Ambient n :=
  fun i => z^(weight i).toNat * x.coord i

theorem weightedOrbit_unit (x : Cone n) (z : ℂˣ) :
    weightedOrbit x z = (z • x).coord := by
  funext i
  change _ = ((z^weight i : ℂˣ):ℂ) * x.coord i
  rw [weightedOrbit,Units.val_zpow_eq_zpow_val,← zpow_natCast,Int.toNat_of_nonneg (weight_pos i).1.le]

theorem weightedOrbit_zero (x : Cone n) : weightedOrbit x 0 = 0 := by
  funext i
  have hi : 0 < (weight i).toNat := by
    have h := (weight_pos i).1
    omega
  rw [weightedOrbit,zero_pow hi.ne',zero_mul,Pi.zero_apply]

theorem continuous_weightedOrbit (x : Cone n) : Continuous (weightedOrbit x) := by
  exact continuous_pi (fun i => (continuous_id.pow _).mul continuous_const)

/-- All degree-zero regular functions on this open cone are constant. -/
theorem regular_invariant_constant (hn : 2 ≤ n) {a : Cone n → ℂ} (ha : RegularCoefficient a)
    (h : ∀ x : Cone n, OffPairs x.coord → ∀ z : ℂˣ, a (z • x) = a x) :
    ∃ c : ℂ, ∀ x : Cone n, OffPairs x.coord → a x = c := by
  obtain ⟨p,hp⟩ := regular_polynomial hn ha
  refine ⟨eval 0 p,?_⟩
  intro x hx
  let f := fun z : ℂ => eval (weightedOrbit x z) p
  have hf : Continuous f := p.continuous_eval.comp (continuous_weightedOrbit x)
  have he : Set.EqOn (fun _ => a x) f {(0:ℂ)}ᶜ := by
    intro z hz
    let u := Units.mk0 z (show z ≠ 0 from hz)
    change a x = eval (weightedOrbit x u) p
    rw [weightedOrbit_unit,← hp _ (hx.scale u),h x hx]
  have h0 := he.closure continuous_const hf (dense_compl_singleton (0:ℂ) 0)
  simpa only [f,weightedOrbit_zero] using h0

end MirrorPeriods.Index

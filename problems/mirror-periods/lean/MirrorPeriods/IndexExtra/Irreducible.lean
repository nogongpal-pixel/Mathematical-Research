module

public import MirrorPeriods.IndexExtra.LocalRegular
public import Mathlib.Topology.Separation.Connected

/-!
# Irreducibility of the weighted hypersurface
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Set

variable {n : ℕ}

theorem regular_finite (hn : 2 ≤ n) {a : Cone n → ℂ} (ha : RegularCoefficient a)
    (hr : (range a).Finite) : ∃ c : ℂ, ∀ x : Cone n, OffPairs x.coord → a x = c := by
  obtain ⟨p,hp⟩ := regular_polynomial hn ha
  refine ⟨eval 0 p,?_⟩
  intro x hx
  let f := fun z : ℂ => eval (weightedOrbit x z) p
  have hf : Continuous f := p.continuous_eval.comp (continuous_weightedOrbit x)
  have he (z : ℂˣ) : f z = a (z • x) := by
    dsimp only [f]
    rw [weightedOrbit_unit,← hp _ (hx.scale z)]
  have hsub : range f ⊆ insert (f 0) (range a) := by
    rintro _ ⟨z,rfl⟩
    by_cases hz : z = 0
    · exact Or.inl (congrArg f hz)
    exact Or.inr ⟨_,(he (Units.mk0 z hz)).symm⟩
  have hs : (range f).Subsingleton :=
    not_nontrivial_iff.mp (fun hh => (isPreconnected_range hf).infinite_of_nontrivial hh
      ((hr.insert _).subset hsub))
  have hh : f (1:ℂˣ) = f 0 := hs ⟨_,rfl⟩ ⟨_,rfl⟩
  rw [he,one_smul] at hh
  simpa only [f,weightedOrbit_zero] using hh

variable {p q : ConePoly n}

theorem factors_zero (he : equationPoly n = p*q) (x : Cone n) :
    eval x.coord p = 0 ∨ eval x.coord q = 0 := by
  rw [← mul_eq_zero,← map_mul,← he,eval_equation]
  exact x.equation

theorem factors_apart (he : equationPoly n = p*q) (x : Cone n)
    (hp : eval x.coord p = 0) : eval x.coord q ≠ 0 :=
  fun hq => x.nonzero (factors_critical he _ hp hq)

noncomputable def splitFunction (p : ConePoly n) (x : Cone n) : ℂ :=
  if eval x.coord p = 0 then 1 else 0

theorem split_left (p : ConePoly n) (x : Cone n) :
    splitFunction p x * eval x.coord p = 0 := by
  by_cases hp : eval x.coord p = 0 <;> simp [splitFunction,hp]

theorem split_right (he : equationPoly n = p*q) (x : Cone n) :
    splitFunction p x * eval x.coord q = eval x.coord q := by
  rcases factors_zero he x with hp|hq
  · simp [splitFunction,hp]
  · simp [hq]

theorem regular_split (hn : 2 ≤ n) (he : equationPoly n = p*q) :
    RegularCoefficient (splitFunction p) := by
  apply regular_of_cover hn
  intro x _
  by_cases hp : eval x.coord p = 0
  · refine ⟨_,regular_eval q,factors_apart he x hp,?_⟩
    exact (regular_eval q).congr fun y _ => (split_right he y).symm
  refine ⟨_,regular_eval p,hp,?_⟩
  exact (regular_constant 0).congr fun y _ => (split_left p y).symm

theorem split_finite (p : ConePoly n) : (range (splitFunction p)).Finite := by
  apply ((finite_singleton (0:ℂ)).insert 1).subset
  rintro _ ⟨x,rfl⟩
  by_cases hp : eval x.coord p = 0 <;> simp [splitFunction,hp]

theorem equation_ne (hn : 2 ≤ n) : equationPoly n ≠ 0 :=
  fun h => equation_free hn (.inr (firstSlot n)) (h.symm ▸ dvd_zero _)

theorem unit_of_open_zero (hn : 2 ≤ n) (he : equationPoly n = p*q)
    (h : ∀ x : Cone n, OffPairs x.coord → eval x.coord p = 0) : IsUnit q := by
  have hv : p ≠ 0 := left_ne_zero_of_mul (he ▸ equation_ne hn)
  have hm : p ∈ coneIdeal n := Ideal.Quotient.eq_zero_iff_mem.mp (open_zero hn h)
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hm
  rw [he,mul_assoc] at hr
  apply isUnit_of_dvd_one
  exact ⟨r,mul_left_cancel₀ hv ((mul_one p).trans hr)⟩

theorem irreducible_equation (hn : 2 ≤ n) : Irreducible (equationPoly n) := by
  constructor
  · intro hu
    obtain ⟨x,_⟩ := free_point hn
    have h := hu.map (eval x.coord)
    exact h.ne_zero ((eval_equation _).trans x.equation)
  intro p q he
  obtain ⟨c,hc⟩ := regular_finite hn (regular_split hn he) (split_finite _)
  by_cases hc0 : c = 0
  · left
    apply unit_of_open_zero hn (he.trans (mul_comm _ _))
    intro x hx
    rw [← split_right he x,hc x hx,hc0,zero_mul]
  right
  apply unit_of_open_zero hn he
  intro x hx
  exact (mul_eq_zero.mp (split_left p x)).resolve_left ((hc x hx).symm ▸ hc0)

theorem cone_prime (hn : 2 ≤ n) : (coneIdeal n).IsPrime :=
  (Ideal.span_singleton_prime (equation_ne hn)).mpr
    (UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_equation hn))

theorem cone_domain (hn : 2 ≤ n) : IsDomain (ConeRing n) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (cone_prime hn)

end MirrorPeriods.Index

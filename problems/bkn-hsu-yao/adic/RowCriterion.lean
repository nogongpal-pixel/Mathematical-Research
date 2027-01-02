/-
Model ID: GPT-6 (exact ID unavailable)
Sharp pole-by-pole test for sequences of vectors spanning a finite
dimensional space, even when the ambient space and row set are infinite.
-/
import PoleFilters
import PolyRoots
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace BKN.Poles
open BKN.ComplexShell BKN.LocalFactors

def law : SeriesLaw factors where
  toEuler := euler
  next a z t := z + (a:ℂ)*t
  solve a z t := add_sub_cancel_right z _
  homogeneous a z y t := by
    change z * y - (a:ℂ) * (z*t) = z * (y - (a:ℂ)*t)
    ring
  zeroMul := zero_mul
  reflect _ h _ e := (mul_eq_zero.mp e).resolve_left h


variable {V I : Type} [AddCommGroup V] [Module ℂ V]

structure Rows (V I : Type) [AddCommGroup V] [Module ℂ V] where
  roots : I → List ℂˣ
  c : I → Module.Dual ℂ V

def Bounded (f : ℕ → V) :=
  ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ n, f n ∈ E

namespace Rows
variable (r : Rows V I)

def Good (f : ℕ → V) :=
  ∀ i, Clears (det (r.roots i)) (gen (fun j => r.c i (f j)))

def S (f : ℕ → V) := Bounded f ∧ r.Good f

def Preserves (l : List ℂˣ) (H : Module.Dual ℂ V) :=
  ∀ f, r.S f → Clears (det l) (gen (fun j => H (f j)))

def Tests (l : List ℂˣ) (H : Module.Dual ℂ V) :=
  ∀ x v, (∀ i, count x (r.roots i) ≤ count x l → r.c i v = 0) → H v = 0

def raw : Coefficients V ℂ ℂˣ I := ⟨r.roots, fun i => r.c i⟩

def expanded : Coefficients V ℂ ℂˣ (I × ℂ) where
  l i := r.roots i.1
  c i v := i.2 * r.c i.1 v

theorem raw_iff (f : ℕ → V) : r.raw.Good factors f ↔ r.Good f :=
  forall_congr' (fun _ => clear_iff _ _)

theorem allScalars {f : ℕ → V} (h : r.Good f) : r.expanded.Good factors f :=
  fun i => law.scaleClear i.2 ((r.raw_iff _).mpr h i.1)

def low (l : List ℂˣ) (x : ℂˣ) :=
  {h : Module.Dual ℂ V | ∃ i, count x (r.roots i) ≤ count x l ∧ h = r.c i}

variable {l : List ℂˣ} {H : Module.Dual ℂ V}

theorem reads [FiniteDimensional ℂ V] (e : r.Tests l H) (x : ℂˣ) :
    H ∈ Submodule.span ℂ (r.low l x) := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℂ (r.low l x))]
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro v hv
  exact e x v (fun i h => (Submodule.mem_dualCoannihilator _).mp hv (r.c i) (Submodule.subset_span ⟨i,h,rfl⟩))

theorem generate {x : ℂˣ} (h : H ∈ Submodule.span ℂ (r.low l x)) :
    ∀ a : ℂ, Coefficients.Generated ops (r.expanded.Costs x l) (fun v => a * H v) := by
  refine Submodule.span_induction
    (p := fun L _ => ∀ a : ℂ, Coefficients.Generated ops (r.expanded.Costs x l) (fun v => a * L v))
    ?_ ?_ ?_ ?_ h
  · rintro L ⟨i,m,rfl⟩ a
    exact .input ⟨(i,a),m,fun _ => rfl⟩
  · exact fun a => .zero _ (fun _ => mul_zero a)
  · intro L M _ _ hL hM a
    exact .same (fun v => (mul_add a (L v) (M v)).symm) (.plus (hL a) (hM a))
  · intro b L _ hb a
    exact .same (fun v => mul_assoc a b (L v)) (hb (a*b))

theorem finite [FiniteDimensional ℂ V] (e : r.Tests l H)
    {f : ℕ → V} (g : r.Good f) :
    Clears (det l) (gen (fun n => H (f n))) :=
  let read : ∀ x, Coefficients.Generated ops (r.expanded.Costs x l) H :=
    fun x => .same (fun v => one_mul (H v)) (r.generate (r.reads e x) 1)
  (clear_iff l _).mp (r.expanded.sufficient factors 1 additive l H read f (r.allScalars g))

def restrict (E : Submodule ℂ V) : Rows E I :=
  ⟨r.roots,fun i => (r.c i).comp E.subtype⟩

theorem sufficient (e : r.Tests l H) : r.Preserves l H :=
  fun f ⟨⟨E,_hE,m⟩,g⟩ =>
    let f' := fun n => (⟨f n,m n⟩ : E)
    let h : (r.restrict E).Tests l (H.comp E.subtype) :=
      fun x v a => e x v a
    (r.restrict E).finite h (f := f') g

theorem vector {v : V} (u : ℕ → ℂ) :
    Bounded (fun n => u n • v) :=
  ⟨Submodule.span ℂ {v},inferInstance,fun n =>
    Submodule.smul_mem _ (u n) (Submodule.subset_span (Set.mem_singleton _))⟩

theorem violates {x : ℂˣ} {v : V}
    (hv : ∀ i, count x (r.roots i) ≤ count x l → r.c i v = 0) (bad : H v ≠ 0) :
    ∃ f, r.S f ∧ ¬Clears (det l) (gen (fun n => H (f n))) := by
  let u := law.pulse x (count x l + 1)
  have eq (c : Module.Dual ℂ V) : (fun n => c (u n • v)) = fun n => ops.mul (c v) (u n) := by
    funext n
    exact (map_smul c (u n) v).trans (mul_comm _ _)
  refine ⟨fun n => u n • v,⟨vector u,fun i => ?_⟩,fun h => ?_⟩
  · rw [eq,←clear_iff]
    exact law.reaches x _ (r.c i v) _ (fun t => hv i (Nat.le_of_lt_succ t))
  rw [eq,←clear_iff] at h
  exact Nat.not_succ_le_self _ (law.forces h bad)

theorem iff_tests : r.Preserves l H ↔ r.Tests l H :=
  ⟨fun p _ _ hv => Classical.byContradiction (fun bad =>
    let ⟨f,h,k⟩ := r.violates hv bad
    k (p f h)),r.sufficient⟩

variable {W J : Type} [AddCommGroup W] [Module ℂ W] (t : Rows W J)

theorem maps (L : V →ₗ[ℂ] W) {f : ℕ → V} (h : Bounded f) :
    Bounded (L ∘ f) :=
  let ⟨E,_hE,e⟩ := h
  ⟨E.map L,inferInstance,fun i => ⟨f i,e i,rfl⟩⟩

def Pass (L : V →ₗ[ℂ] W) :=
  ∀ f, r.S f → t.S (L ∘ f)

theorem criterion (L : V →ₗ[ℂ] W) :
    r.Pass t L ↔ ∀ j, r.Tests (t.roots j) ((t.c j).comp L) :=
  ⟨fun p j => r.iff_tests.mp (fun f h => (p f h).2 j),
    fun b f h => ⟨maps L h.1,fun j => r.iff_tests.mpr (b j) f h⟩⟩


open Filter

theorem tail {f g : ℕ → V} {n m : ℕ} (p : ∀ i, g (i+n) = f (i+m))
    (z : r.S f) : r.S g :=
  let ⟨D,_hD,hD⟩ := z.left
  let E := Submodule.span ℂ (g '' (Set.Iio n))
  let _hE := FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio n).image g)
  let inSum : ∀ i, g i ∈ D ⊔ E :=
    fun i => match lt_or_ge i n with
    | .inl h => Submodule.mem_sup_right (Submodule.subset_span ⟨_,h,rfl⟩)
    | .inr h =>
      let u := (congrArg g (Nat.sub_add_cancel h)).symm.trans (p (i-n))
      Submodule.mem_sup_left (u.symm ▸ hD (i-n+m))
  ⟨⟨D ⊔ E,Submodule.finiteDimensional_sup _ _ ,inSum⟩,
    fun i => (clear_iff _ _).mp (factors.shift _ n m
      (fun j => congrArg (r.c i) (p j)) ((clear_iff _ _).mpr (z.right i)))⟩

theorem eventually {f g : ℕ → V} (e : g =ᶠ[atTop] f) (z : r.S f) : r.S g :=
  let ⟨n,hn⟩ := eventually_atTop.mp e
  r.tail (n := n) (m := n) (fun _ => hn _ (Nat.le_add_left _ _)) z

theorem eventual_criterion (L : V →ₗ[ℂ] W) :
    (∀ (f : ℕ → V) (g : ℕ → W), r.S f → g =ᶠ[atTop] (L ∘ f) → t.S g) ↔
    ∀ j, r.Tests (t.roots j) ((t.c j).comp L) :=
  ⟨fun h => (r.criterion t L).mp (fun f p => h f _ p Filter.EventuallyEq.rfl),
    fun h f _ p e => t.eventually e ((r.criterion t L).mpr h f p)⟩

end Rows
end BKN.Poles

#print axioms BKN.Poles.Rows.violates
#print axioms BKN.Poles.Rows.iff_tests
#print axioms BKN.Poles.Rows.criterion
#print axioms BKN.Poles.Rows.tail
#print axioms BKN.Poles.Rows.eventual_criterion

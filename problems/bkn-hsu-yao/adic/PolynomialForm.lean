/-
Model ID: GPT-6 (exact ID unavailable)
A shell criterion with complex polynomials. The tests in the generic
set are supplied by complex Laurent coordinate slices over compact tori.
-/
import HeightGamma
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
namespace BKN.ComplexShell
open BKN.LocalFactors
open BKN.Faces

/-- Dropping an initial polynomial and translating degrees preserve
the finite-tail condition after any other factors are applied. -/
theorem trim (l k : List ℂˣ) (u : ℕ → ℂ) :
    factors.Clear k (factors.multiply l u) ↔ factors.Clear k (factors.factors l u) :=
  let e := factors.offset l u u 0 (fun _ => rfl)
  ⟨fun c => factors.shift k 0 (0+l.length) e c,
   fun c => factors.shift k (0+l.length) 0 (fun n => (e n).symm) c⟩

theorem properMixed (a : WeightPass.System) (l : List ℂˣ) (u : ℕ → ℂ)
    (r : ∃ D : Poly, D ≠ 0 ∧ Clears D ((det l:Series) * gen u))
    (h : ∀ y : ℂ, y ≠ 0 → ∃ L : WeightPass.Level, ∃ f,
      L.op.Pass f ∧ (L.regular f → Regular ((det l : Series) * gen u) y) ∧
      ((∀ k, (a.family k).Cleared) →
         L.tower.Stable ∧ ∀ j, j < L.tower.length → L.Terms j)) :
    Datum.Mixed (d := factors) a l u := by
  rw [←genMultiply] at r h
  obtain ⟨k,hk⟩ := (rational_iff _).mpr r
  refine ⟨⟨k,(trim l k u).mp hk⟩,fun x => ?_⟩
  obtain ⟨L,F,p,s,t⟩ := h (x:ℂ)⁻¹ (inv_ne_zero x.ne_zero)
  refine ⟨L,F,p,fun v => ?_,t⟩
  obtain ⟨m,z,c⟩ := (regular_iff _ x).mpr (s v)
  exact ⟨m,z,(trim l m u).mp c⟩


variable (D : Datum factors)

def spectral (i : D.I) (f : D.X i → ℂ) :=
  D.Basic i f ∧ ∀ t c, Clears (det (D.roots i t)) (gen (D.shell i t c f))

theorem spectral_iff (i : D.I) (f : D.X i → ℂ) : spectral D i f ↔ D.S i f :=
  and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => (clear_iff _ _).symm

def equalPolys := ∀ i t r, D.Share i t r → det (D.roots i t) = det (D.roots i r)

theorem equal_iff : equalPolys D ↔ D.EqualFactors :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => det_iff _ _

/-- The unit group is supplied inside the topological monoid. Only
restrictions of locally constant functions enter the assertion. -/
structure Chart where
  Y : D.I → Type
  topo : ∀ i, TopologicalSpace (Y i)
  includePt : ∀ i, D.X i → Y i
  restrict : ∀ i h, D.LC i h ↔ ∃ H : Y i → ℂ, @IsLocallyConstant _ _ (topo i) H ∧
    ∀ x, H (includePt i x) = h x

variable {D} (m : Chart D)
attribute [instance] Chart.topo

def Local (i : D.I) :=
  ∀ (h : m.Y i → ℂ), IsLocallyConstant h → ∀ f, spectral D i f →
    spectral D i (fun x => h (m.includePt i x) * f x)

theorem local_iff (i : D.I) : Local m i ↔ D.Locality i := by
  constructor
  · intro L h f hh hf
    obtain ⟨H,c,e⟩ := (m.restrict i h).mp hh
    have he : D.product h f = fun x => H (m.includePt i x) * f x := funext fun x => congrArg (· * f x) (e x).symm
    rw [he]
    exact (spectral_iff D i _).mp (L H c f ((spectral_iff D i f).mpr hf))
  intro L h hh f hf
  exact (spectral_iff D i _).mpr (L (fun x => h (m.includePt i x)) f ((m.restrict i _).mpr ⟨h,hh,fun _ => rfl⟩) ((spectral_iff D i f).mp hf))

def numerator (t : D.T D.origin) (v : D.V D.origin t) (f : D.X D.origin → ℂ) (n : ℕ) :=
  let l := D.roots D.origin t
  PowerSeries.coeff (n+l.length) ((det l : Series) * gen (D.shell D.origin t v f))

theorem num_eq (t : D.T D.origin) (v : D.V D.origin t) (f : D.X D.origin → ℂ) (n : ℕ) :
    numerator (D := D) t v f n =
      factors.factors (D.roots D.origin t) (D.shell D.origin t v f) n := by
  let l := D.roots D.origin t
  have e := factors.offset l (D.shell D.origin t v f) (D.shell D.origin t v f) 0 (fun _ => rfl) n
  rw [Nat.zero_add] at e
  simpa only [numerator, ←genMultiply, gen, PowerSeries.coeff_mk] using e.symm

variable (b : D.Rows)

/-- Parametrize the test with fixed vectors over a compact unitary
twist torus. The exclusion locus is fixed for the chosen test. -/
structure TorusAt (t : D.T D.origin) (v : D.V D.origin t) where
  n : ℕ
  point : (Fin n → Circle) → D.T D.origin
  vector : ∀ z, D.V D.origin (point z)
  base : Fin n → Circle
  through : ∀ f, D.Basic D.origin f →
    numerator (D := D) (point base) (vector base) f = numerator (D := D) t v f
  active : Set (Fin n → Circle)
  ho : IsOpen active
  hd : Dense active
  usePoint : ∀ z ∈ active, b.good (point z)
  continuous : ∀ f, D.Basic D.origin f → ∀ k,
    Continuous (fun z => numerator (D := D) (point z) (vector z) f k)
  laurent : ∀ f, D.Basic D.origin f → ∀ k,
    Locality.LaurentSlices (fun z => numerator (D := D) (point z) (vector z) f k)

def Tori := ∀ t v, Nonempty (TorusAt b t v)

theorem avoidRows (a : Tori b) :
    ∀ f, D.Basic D.origin f → ∀ t v, ∃ r w, b.good r ∧ ∀ n,
      factors.factors (D.roots D.origin r) (D.shell D.origin r w f) n = 0 →
      factors.factors (D.roots D.origin t) (D.shell D.origin t v f) n = 0 :=
  fun f hf t v =>
    let ⟨s⟩ := a t v
    let ⟨z,hz,g⟩ := avoid s.ho s.hd
      (fun n y => numerator (D := D) (s.point y) (s.vector y) f n)
      (s.continuous f hf) (s.laurent f hf)
    ⟨s.point z,s.vector z,s.usePoint z hz,fun n e =>
      (num_eq (D := D) t v f n).symm.trans
        ((congrFun (s.through f hf).symm n).trans
          (g n ((num_eq (D := D) _ _ _ _).trans e) s.base))⟩

theorem mapSpan {P Q : (ℕ → ℂ) → Prop} (h : ∀ f, P f → Q f) {f} (v : Span ops P f) :
    Span ops Q f :=
  Anchored.Ops.Pieces.rec (motive := fun t _ => Span ops Q t)
    (fun e => .compact e) (fun e => .residual (h _ e))
    (fun _ e => False.elim e)
    (fun _ _ x y => .sum x y)
    (fun a b e _ x => .shift a b e x) v

def Proper (a : WeightPass.System) (l : List ℂˣ) (f : ℕ → ℂ) :=
  let v := (det l : Series) * gen f
  (∃ p : Poly, p ≠ 0 ∧ Clears p v) ∧
  ∀ z : ℂ, z ≠ 0 → ∃ L : WeightPass.Level, ∃ F,
    L.op.Pass F ∧ (L.regular F → Regular v z) ∧
    ((∀ k, (a.family k).Cleared) →
      L.tower.Stable ∧ ∀ j, j < L.tower.length → L.Terms j)

/-- Only geometric inputs and regularity on the operator terms are left
in this test. The conclusion is the simultaneous complex polynomial
condition for the product at every twist. -/
structure Reduction (a : WeightPass.System) : Prop where
  bounded : ∀ h f, D.LC D.origin h → spectral D D.origin f → D.Basic D.origin (D.product h f)
  tori : Tori b
  first : ∀ t, b.good t → ∀ v, ∃ c, ∀ f n,
    b.pair t D.origin c f n = D.shell D.origin t v f n
  cut : ∀ t, b.good t → ∀ i u, b.WithMultiplier t i u →
    ops.Pieces D.rank (b.Plain t) (b.WithMultiplier t) i u
  induced : ∀ t, b.good t → ∀ i f, spectral D i f → ∀ c,
    let l := D.roots D.origin t
    Span ops (fun u => D.Direct l u ∨ Proper a l u) (b.pair t i c f)

theorem reduction {a : WeightPass.System} (e : Reduction b a) : b.Expansion a where
  bounded _ f h z := e.bounded _ f h ((spectral_iff D _ f).mpr z)
  avoid := avoidRows b e.tori
  first := e.first
  cut := e.cut
  induced := fun t ht i f hf c =>
    mapSpan (P := fun u => D.Direct (D.roots D.origin t) u ∨ Proper a (D.roots D.origin t) u)
      (fun u h => h.imp_right (fun z => properMixed a _ u z.1 z.2))
      (e.induced t ht i f ((spectral_iff D i f).mpr hf) c)

theorem sufficient {a : WeightPass.System} (r : Reduction b a) (p : D.Interpolation)
    (e : equalPolys D) : Local m D.origin :=
  (local_iff m D.origin).mpr ((reduction b r).sufficient p ((equal_iff D).mp e))

theorem compatible {a : WeightPass.System} (r : Reduction b a) (p : D.Interpolation)
    (j : D.scale.Back) (e : D.SameDiagonal) : Local m D.origin :=
  (local_iff m D.origin).mpr (D.localOfSame j p (reduction b r) e)

end BKN.ComplexShell
#print axioms BKN.ComplexShell.properMixed
#print axioms BKN.ComplexShell.avoidRows
#print axioms BKN.ComplexShell.sufficient
#print axioms BKN.ComplexShell.compatible

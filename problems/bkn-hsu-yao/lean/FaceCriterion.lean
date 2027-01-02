/-
Model ID: GPT-6 (exact ID unavailable)
An interface theorem for Hsu–Yao locality. The external inputs are
specified below, separately for each direction. The coefficients, local
charts, Bernstein data and their identities have to be supplied.
-/
import StringRatio
import FaceSpan
import WeightPass

namespace BKN.Faces
open BKN.LocalFactors
variable {A R : Type} {s : Anchored.Ops A} {d : LinearFactor s R}

/-- Face zero is the original datum. A test specifies its inducing
datum and twist, separate from the chosen smooth matrix coefficient.
A row starts at some sufficiently negative shell, so changes of starting
degree only give shifts and finite corrections. -/
structure Datum (d : LinearFactor s R) where
  scale : Scale R
  add : d.Additive
  I : Type
  origin : I
  rank : I → Nat
  X : I → Type
  T : I → Type
  V : (i : I) → T i → Type
  LC : (i : I) → (X i → A) → Prop
  Basic : (i : I) → (X i → A) → Prop
  Res : (i : I) → (X i → A) → Prop
  Share : (i : I) → T i → T i → Prop
  symm : ∀ i t r, Share i t r → Share i r t
  blocks : (i : I) → T i → List (StringBlock R)
  unitary : ∀ i t b, b ∈ blocks i t → scale.Unitary b
  shell : (i : I) → (t : T i) → V i t → (X i → A) → Nat → A

namespace Datum
variable (D : Datum d)

def product {i : D.I} (h f : D.X i → A) := fun x => s.mul (h x) (f x)

def roots (i : D.I) (t : D.T i) := Scale.den (D.blocks i t)

def S (i : D.I) (f : D.X i → A) :=
  D.Basic i f ∧ ∀ t v, d.Clear (D.roots i t) (D.shell i t v f)

def Locality (i : D.I) :=
  ∀ h f, D.LC i h → D.S i f → D.S i (D.product h f)

def Residual (i : D.I) :=
  ∀ h f, D.Res i h → D.S i f → D.S i (D.product h f)

def EqualFactors [DecidableEq R] := ∀ i t r, D.Share i t r →
  ∀ x, count x (D.roots i t) = count x (D.roots i r)


/-- Constant terms and coefficient expansions used in the reverse
direction. C is the full constant term. Pick takes its height zero part.
For the first test one can choose a coefficient and a compact subgroup
together. The equality uses the whole diagonal determinant B(qt)/B(t),
before cancellation of any common factors. -/
structure Detection (g : Euler d) where
  C : (i : D.I) → (D.X D.origin → A) → D.X i → A
  Pick : (i : D.I) → (D.X i → A) → D.X i → A
  selected : (i : D.I) → (D.X i → A) → Prop
  slice : ∀ i f, D.S D.origin f → selected i (C i f) → D.S i (C i f)
  lift : ∀ i h, D.Res i h → ∃ H, D.LC D.origin H ∧ ∀ f,
    selected i (C i (D.product H f)) ∧ ∀ t v n,
      D.shell i t v (C i (D.product H f)) n =
        D.shell i t v (D.product h (Pick i (C i f))) n
  realize : ∀ i t, ∃ f, D.S D.origin f ∧ ∃ v : D.V i t, ∀ n,
    let l := D.scale.base (D.blocks i t)
    let u := D.shell i t v (Pick i (C i f))
    d.multiply l u n = d.multiply (l.map D.scale.q) g.delta n
  matchCoeff : ∀ i t r, D.Share i t r → ∀ f, D.S D.origin f → ∀ v,
    Span s (fun u => ∃ h, D.Res i h ∧ ∃ w, ∀ n,
      D.shell i r w (D.product h (Pick i (C i f))) n = u n)
      (D.shell i t v (Pick i (C i f)))

namespace Detection
variable {D} {g : Euler d} (b : D.Detection g)

theorem height (loc : D.Locality D.origin) (i : D.I) (t : D.T i) (v : D.V i t)
    {f h} (hf : D.S D.origin f) (hh : D.Res i h) :
    d.Clear (D.roots i t) (D.shell i t v (D.product h (b.Pick i (b.C i f)))) :=
  let ⟨H,hH,w⟩ := b.lift i h hh
  let z := b.slice i (D.product H f) (loc H f hH hf) (w f).1
  LinearFactor.transport (z.2 t v)
    (d.congrFactors (D.roots i t) _ _ ((w f).2 t v))

include b
variable [DecidableEq R]

theorem lower (loc : D.Locality D.origin) (i : D.I) (t r : D.T i) (sh : D.Share i t r) :
    ∀ x, count x (D.roots i t) ≤ count x (D.roots i r) :=
  let ⟨f,hf,v,hv⟩ := b.realize i t
  let p := b.Pick i (b.C i f)
  let test := b.matchCoeff i t r sh f hf v
  let c := spanClear d D.add (D.roots i r) (P := fun u =>
      ∃ h, D.Res i h ∧ ∃ w, ∀ n, D.shell i r w (D.product h p) n = u n)
    (fun u hu =>
      let ⟨_h,hh,w,e⟩ := hu
      LinearFactor.transport (b.height loc i r w hf hh)
        (d.congrFactors _ _ u e)) test
  D.scale.fullPoles g (D.blocks i t) (D.unitary i t) (D.shell i t v p) hv (D.roots i r) c

theorem necessary (loc : D.Locality D.origin) : D.EqualFactors :=
  fun i t r h x => Nat.le_antisymm (b.lower loc i t r h x)
    (b.lower loc i r t (D.symm i t r h) x)

end Detection

/-- Input from restriction to the active factor and interpolation
on the compact residual projection. -/
structure Interpolation : Prop where
  bounded : ∀ i h f, D.Res i h → D.S i f → D.Basic i (D.product h f)
  replace : ∀ i h f, D.Res i h → D.S i f → ∀ t v,
    Span s (fun u => ∃ r, D.Share i t r ∧ ∃ w, ∀ n, D.shell i r w f n = u n)
      (D.shell i t v (D.product h f))

theorem residual [DecidableEq R] (b : D.Interpolation) (e : D.EqualFactors) :
    ∀ i, D.Residual i :=
  fun i h f hh hf => ⟨b.bounded i h f hh hf,fun t v =>
    spanClear d D.add (D.roots i t)
      (P := fun u => ∃ r, D.Share i t r ∧ ∃ w, ∀ n, D.shell i r w f n = u n)
      (fun u hu =>
        let ⟨r,sh,w,z⟩ := hu
        d.change _ _ _ (e i t r sh) (LinearFactor.transport (hf.2 r w)
          (d.congrFactors _ _ u z))) (b.replace i h f hh hf t v)⟩

/-- A scalar coefficient on one projected discrete series Jacquet
module. Rationality comes from the central polynomial denominator.
The last two inputs are the refined strict selections and their
passage to individual terms on the module, including size zero. -/
def Mixed (a : WeightPass.System) (l : List R) (u : Nat → A) :=
  d.Rational (d.factors l u) ∧ ∀ x, ∃ L : WeightPass.Level, ∃ f,
    L.op.Pass f ∧ (L.regular f → d.Regular (d.factors l u) x) ∧
    ((∀ k, (a.family k).Cleared) →
      L.tower.Stable ∧ ∀ j, j < L.tower.length → L.Terms j)

theorem mixed (a : WeightPass.System) (l : List R) (u : Nat → A)
    (h : Mixed (d := d) a l u) : d.Clear l u :=
  d.finite h.1 (fun x =>
    let ⟨L,f,p,r,t⟩ := h.2 x
    let ⟨stable,terms⟩ := t a.allRanks
    r (L.solve stable terms f p))

/-- In a whole-group summand one can apply a defining test directly. -/
def Direct [DecidableEq R] (l : List R) (u : Nat → A) :=
  ∃ i r, (∀ x, count x l = count x (D.roots i r)) ∧
    ∃ f, D.S i f ∧ ∃ v, ∀ n, D.shell i r v f n = u n

theorem direct [DecidableEq R] (l : List R) (u : Nat → A) (h : D.Direct l u) :
    d.Clear l u :=
  let ⟨_i,r,e,_f,hf,v,z⟩ := h
  d.change _ _ _ e (LinearFactor.transport (hf.2 r v) (d.congrFactors _ _ u z))

/-- The outer test stays fixed throughout. The vector spaces of
coefficients C include generalized eigenspaces of the Jacquet modules. -/
structure Rows where
  C : D.T D.origin → D.I → Type
  pair : (t : D.T D.origin) → (i : D.I) → C t i → (D.X i → A) → Nat → A
  good : D.T D.origin → Prop

namespace Rows
variable {D} (b : D.Rows)

def Plain (t : D.T D.origin) (i : D.I) (u : Nat → A) :=
  ∃ h f, D.Res i h ∧ D.S i f ∧ ∃ v, ∀ n, b.pair t i v (D.product h f) n = u n

def WithMultiplier (t : D.T D.origin) (i : D.I) (u : Nat → A) :=
  ∃ h f, D.LC i h ∧ D.S i f ∧ ∃ v, ∀ n, b.pair t i v (D.product h f) n = u n

/-- 'avoid' chooses one generic test avoiding the zeros of countably
many nonzero Laurent coefficients. 'cut' is a chart expansion.
'induced' is the geometric lemma at a generic twist, followed by
projection to actual supports. -/
structure Expansion [DecidableEq R] (a : WeightPass.System) : Prop where
  bounded : ∀ h f, D.LC D.origin h → D.S D.origin f → D.Basic D.origin (D.product h f)
  avoid : ∀ f, D.Basic D.origin f → ∀ t v, ∃ r w, b.good r ∧ ∀ n,
    d.factors (D.roots D.origin r) (D.shell D.origin r w f) n = s.zero →
    d.factors (D.roots D.origin t) (D.shell D.origin t v f) n = s.zero
  first : ∀ t, b.good t → ∀ v, ∃ c, ∀ f n,
    b.pair t D.origin c f n = D.shell D.origin t v f n
  cut : ∀ t, b.good t → ∀ i u, b.WithMultiplier t i u →
    s.Pieces D.rank (b.Plain t) (b.WithMultiplier t) i u
  induced : ∀ t, b.good t → ∀ i f, D.S i f → ∀ c,
    let l := D.roots D.origin t
    Span s (fun u => D.Direct l u ∨ Mixed (d := d) a l u) (b.pair t i c f)

namespace Expansion
variable {b} [DecidableEq R] {a : WeightPass.System} (e : b.Expansion a)

include e

theorem initial (q : ∀ i, D.Residual i) (t : D.T D.origin) (ht : b.good t) :
    ∀ i u, b.Plain t i u → d.Clear (D.roots D.origin t) u :=
  fun i u hu =>
    let ⟨h,f,hh,hf,c,z⟩ := hu
    let l := D.roots D.origin t
    let y := e.induced t ht i (D.product h f) (q i h f hh hf) c
    let r := spanClear d D.add l (P := fun w => D.Direct l w ∨ Mixed (d := d) a l w)
      (fun w hw => match hw with
        | .inl r => D.direct l w r
        | .inr r => mixed a l w r) y
    LinearFactor.transport r (d.congrFactors l _ u z)

theorem generic (q : ∀ i, D.Residual i) (t : D.T D.origin) (ht : b.good t) :
    ∀ i u, b.WithMultiplier t i u → d.Clear (D.roots D.origin t) u :=
  d.descend D.add (D.roots D.origin t) (e.initial q t ht) (e.cut t ht)

theorem sufficient (p : D.Interpolation) (eq : D.EqualFactors) : D.Locality D.origin :=
  fun h f hh hf =>
    let ba := e.bounded h f hh hf
    ⟨ba,fun t v =>
      let ⟨r,w,hr,avoid⟩ := e.avoid (D.product h f) ba t v
      let ⟨c,hc⟩ := e.first r hr w
      let ⟨N,hN⟩ := e.generic (D.residual p eq) r hr D.origin
        (D.shell D.origin r w (D.product h f)) ⟨h,f,hh,hf,c,hc _⟩
      ⟨N,fun n => avoid (n+N) (hN n)⟩⟩

end Expansion
end Rows

/-- Conditional coefficient criterion. No assumption states locality
or equality of the factors. The analytic and representation-theoretic
content of the three input structures must be established separately. -/
theorem criterion [DecidableEq R] {g : Euler d} {a : WeightPass.System}
    {b : D.Rows} (det : D.Detection g) (p : D.Interpolation) (e : b.Expansion a) :
    D.Locality D.origin ↔ D.EqualFactors :=
  ⟨det.necessary,e.sufficient p⟩

end Datum
end BKN.Faces

#print axioms BKN.Faces.Datum.Detection.necessary
#print axioms BKN.Faces.Datum.residual
#print axioms BKN.Faces.Datum.mixed
#print axioms BKN.Faces.Datum.Rows.Expansion.generic
#print axioms BKN.Faces.Datum.Rows.Expansion.sufficient
#print axioms BKN.Faces.Datum.criterion

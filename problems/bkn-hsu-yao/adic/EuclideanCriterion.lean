/-
Model ID: GPT-6 (exact ID unavailable)
A complex shell formulation with prescribed tempered strings.
The remaining hypotheses describe restrictions and inductions,
central interpolation and the height expansion on clopen cells.
-/
import ProjectedSystem
import ClopenHeight
import LocalSaturation

noncomputable section
namespace BKN.ComplexShell
open BKN.LocalFactors BKN.Faces Polynomial

theorem appendDet (l r : List ℂˣ) : det (l ++ r) = det l * det r :=
  (detProduct _).trans ((congrArg List.prod (List.map_append (f := line))).trans
    ((List.prod_append).trans (congrArg₂ (· * ·) (detProduct l).symm (detProduct r).symm)))


theorem offZero (x : ℂˣ) {c : ℂ} (h : c ≠ 0) (n : ℕ) (l : List ℂˣ) :
    rootMultiplicity (x:ℂ)⁻¹ (C c * X ^ n * det l) = count x l := by
  have nv := mul_ne_zero (C_ne_zero.mpr h) (pow_ne_zero n X_ne_zero)
  rw [rootMultiplicity_mul (mul_ne_zero nv (det_ne l))]
  have off : ¬IsRoot (C c * X ^ n) (x:ℂ)⁻¹ := by
    simp [IsRoot, h, x.ne_zero]
  rw [rootMultiplicity_eq_zero off,zero_add,←count_roots,rootsCount]
/-- Equality of gamma ratios up to a Laurent monomial. Multiplying out
the denominators at all points of an infinite set suffices. -/
def Ratio (w : Scale ℂˣ) (l r : List ℂˣ) :=
  ∃ (c d : ℂ) (n m : ℕ), c ≠ 0 ∧ d ≠ 0 ∧
    {z : ℂ | eval z (C c * X ^ n * (det l * det (r.map w.q))) =
      eval z (C d * X ^ m * (det r * det (l.map w.q)))}.Infinite

theorem sameGamma {w : Scale ℂˣ} {l r : List ℂˣ} (h : Ratio w l r) : w.SameGamma l r := by
  obtain ⟨c,d,n,m,hc,hd,z⟩ := h
  intro x
  have h := eq_of_infinite_eval_eq _ _ z
  rw [←appendDet,←appendDet] at h
  rw [←countAppend,←countAppend,←offZero x hc n,←offZero x hd m,h]

open Filter Topology Set MeasureTheory
/-- A continuous family of motions that includes the identity.
In the application these are left and right translations together. -/
theorem uniformLC {U Y : Type} [TopologicalSpace U] [TopologicalSpace Y]
    {S : Set Y} (hs : IsCompact S) (e : U) (a : U × Y → Y)
    (ha : Continuous a) (id : ∀ y, a (e,y) = y)
    {h : Y → ℂ} (hh : IsLocallyConstant h) :
    ∀ᶠ u in 𝓝 e, ∀ y ∈ S, h (a (u,y)) = h y := by
  let b := fun p : U × Y => h (a p) - h p.2
  have lc : IsLocallyConstant b := ((hh.comp_continuous ha).prodMk (hh.comp_continuous continuous_snd)).comp (fun z => z.1 - z.2)
  have z : {e} ×ˢ S ⊆ b ⁻¹' {0} := by
    rintro ⟨u,y⟩ ⟨rfl : u = e,_⟩
    simp [b, id]
  obtain ⟨A,B,hA,_,he,hB,k⟩ := generalized_tube_lemma isCompact_singleton hs (IsLocallyConstant.iff_isOpen_fiber.mp lc 0) z
  filter_upwards [hA.mem_nhds (singleton_subset_iff.mp he)] with u hu
  exact fun y hy => sub_eq_zero.mp (k (show (u,y) ∈ A ×ˢ B from ⟨hu,hB hy⟩))

structure Model where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [meas : MeasurableSpace G]
  dx : Measure G
  Y : Type
  [monoid : Monoid Y]
  [space : TopologicalSpace Y]
  inc : G →* Y
  motion : Continuous (fun p : (G × G) × Y => inc p.1.1 * p.2 * inc p.1.2)
  degree : G → ℤ
  lower : ∀ S : Set Y, IsCompact S → ∃ j : ℤ, ∀ g, inc g ∈ S → j ≤ degree g

attribute [instance] Model.group Model.top Model.meas Model.monoid Model.space

namespace Model
variable (m : Model)
def Basic (f : m.G → ℂ) :=
  (∃ S : Set m.Y, IsCompact S ∧ ∀ g, f g ≠ 0 → m.inc g ∈ S) ∧
  ∀ᶠ p in 𝓝 ((1,1) : m.G × m.G), ∀ g, f (p.1 * g * p.2) = f g

def Restriction (h : m.G → ℂ) :=
  ∃ H : m.Y → ℂ, IsLocallyConstant H ∧ ∀ x, H (m.inc x) = h x

def levels (f : m.G → ℂ) := {j | ∃ g, f g ≠ 0 ∧ m.degree g = j}

theorem bounded {f : m.G → ℂ} (e : m.Basic f) : BddBelow (m.levels f) :=
  let ⟨S,s,hS⟩ := e.1
  let ⟨j,hj⟩ := m.lower S s
  ⟨j,fun _ ⟨g,hg,eq⟩ => (hj _ (hS g hg)).trans_eq eq⟩

def first (f : m.G → ℂ) := sInf (m.levels f)

theorem first_le {f : m.G → ℂ} (e : m.Basic f) {g} (hg : f g ≠ 0) :
    m.first f ≤ m.degree g :=
  csInf_le (m.bounded e) ⟨g,hg,rfl⟩

theorem first_eq {f : m.G → ℂ} (e : m.Basic f) {j : ℤ}
    (u : ∀ g, f g ≠ 0 → j ≤ m.degree g)
    (r : ∃ g, f g ≠ 0 ∧ m.degree g = j) : m.first f = j :=
  le_antisymm (csInf_le (m.bounded e) r)
    (le_csInf ⟨_, r⟩ (fun _ ⟨_,hg,eq⟩ => (u _ hg).trans_eq eq))

theorem product {f h : m.G → ℂ} (hh : m.Restriction h) (hf : m.Basic f) :
    m.Basic (fun x => h x * f x) := by
  obtain ⟨H,hc,e⟩ := hh
  obtain ⟨⟨S,s,b⟩,r⟩ := hf
  refine ⟨⟨S,s,fun g ne => b g (right_ne_zero_of_mul ne)⟩,?_⟩
  have w := uniformLC s ((1,1) : m.G × m.G) _ m.motion (fun y => by simp) hc
  filter_upwards [r,w] with p hp hu
  intro g
  rw [hp]
  by_cases z : f g = 0
  · simp [z]
  rw [←e,←e,map_mul,map_mul,hu _ (b _ z)]

/-- The grading integral over a single shell. The origin depends on
the input function, and works simultaneously for all its tests. -/
def row (c f : m.G → ℂ) (n : ℕ) :=
  ∫ g in {g | m.degree g = m.first f + n}, f g * c g ∂m.dx

end Model

/-- The groups need not be split and the measure need not be normalized.
The vectors stand for choices of two vectors in a matrix coefficient. -/
structure Tests (q : ℝ) where
  hq : 1 < q
  I : Type
  origin : I
  rank : I → ℕ
  x : I → Model
  T : I → Type
  V : (i : I) → T i → Type
  matrix : ∀ i (t : T i), V i t → (x i).G → ℂ
  residual : ∀ i, ((x i).G → ℂ) → Prop
  extendsLC : ∀ i h, residual i h → (x i).Restriction h
  shares : ∀ i, T i → T i → Prop
  symm : ∀ i t r, shares i t r → shares i r t
  blocks : ∀ i, T i → List (StringBlock ℂˣ)
  temper : ∀ i t b, b ∈ blocks i t → Tempered q b

namespace Tests
variable {q : ℝ} (t : Tests q)
def data : Datum factors where
  scale := scale t.hq
  add := additive
  I := t.I
  origin := t.origin
  rank := t.rank
  X i := (t.x i).G
  T := t.T
  V := t.V
  LC i := (t.x i).Restriction
  Basic i := (t.x i).Basic
  Res := t.residual
  Share := t.shares
  symm := t.symm
  blocks := t.blocks
  unitary i r b e := unitary t.hq (t.temper i r b e)
  shell i r v := (t.x i).row (t.matrix i r v)

def chart : Chart t.data where
  Y i := (t.x i).Y
  topo i := (t.x i).space
  includePt i := (t.x i).inc
  restrict _ _ := Iff.rfl


/-- Shell formulation using integrals at every grading. -/
def S (i : t.I) (f : (t.x i).G → ℂ) :=
  (t.x i).Basic f ∧ ∀ r v, ∃ P : Poly,
    (det (Scale.den (t.blocks i r)) : Series) *
      gen ((t.x i).row (t.matrix i r v) f) = P

def Locality :=
  ∀ (h : (t.x t.origin).Y → ℂ), IsLocallyConstant h →
    ∀ f, t.S t.origin f → t.S t.origin (fun g => h ((t.x t.origin).inc g) * f g)

def Match := ∀ i r s, t.shares i r s →
  det (Scale.den (t.blocks i r)) = det (Scale.den (t.blocks i s))

/-- The row identities for compact sections, cutting and residual
interpolation have not been deduced for reductive groups here. -/
structure Passage (b : t.data.Rows) (s : Directions.Ranks) : Prop where
  tori : Tori b
  first : ∀ r, b.good r → ∀ v, ∃ c, ∀ f n,
    b.pair r t.origin c f n = t.data.shell t.origin r v f n
  cut : ∀ r, b.good r → ∀ i u, b.WithMultiplier r i u →
    ops.Pieces t.rank (b.Plain r) (b.WithMultiplier r) i u
  induced : ∀ r, b.good r → ∀ i f, t.S i f → ∀ c,
    let l := t.data.roots t.origin r
    Span ops (fun u => t.data.Direct l u ∨ Proper s.system l u) (b.pair r i c f)
  replace : ∀ i h f, t.residual i h → t.S i f → ∀ r v,
    Span ops (fun u => ∃ r', t.shares i r r' ∧ ∃ w, ∀ n,
      t.data.shell i r' w f n = u n)
      (t.data.shell i r v (t.data.product h f))

variable {t} {b : t.data.Rows} {s : Directions.Ranks} (p : t.Passage b s)
include p

theorem Passage.toReduction : Reduction b s.system :=
  ⟨fun _ _ h e => (t.x _).product h e.left,p.tori,p.first,p.cut,p.induced⟩

theorem Passage.interpolation : t.data.Interpolation :=
  ⟨fun i h _ e z => (t.x i).product (t.extendsLC i h e) z.1,
    fun i h f e z => p.replace i h f e ((spectral_iff _ _ _).mpr z)⟩

theorem criterion (a : Ambient t.chart (prime t.hq)) : t.Locality ↔ t.Match :=
  a.criterion p.interpolation p.toReduction

theorem ofDiagonal (d : ∀ i r r', t.shares i r r' →
    det ((scale t.hq).base (t.blocks i r)) = det ((scale t.hq).base (t.blocks i r'))) :
    t.Locality :=
  compatible t.chart b p.toReduction p.interpolation (back t.hq)
    (fun i r r' h => (det_iff _ _).mp (d i r r' h))

theorem ofGamma (d : ∀ i r r', t.shares i r r' →
    Ratio (scale t.hq) ((scale t.hq).base (t.blocks i r))
      ((scale t.hq).base (t.blocks i r'))) :
    t.Locality :=
  (local_iff t.chart t.origin).mpr (t.data.localOfRatio (back t.hq) p.interpolation
    (reduction b p.toReduction) (fun i r r' h => sameGamma (d i r r' h)))

end Tests
end BKN.ComplexShell

#print axioms BKN.ComplexShell.sameGamma
#print axioms BKN.ComplexShell.uniformLC
#print axioms BKN.ComplexShell.Model.first_eq
#print axioms BKN.ComplexShell.Model.product
#print axioms BKN.ComplexShell.Tests.criterion
#print axioms BKN.ComplexShell.Tests.ofDiagonal
#print axioms BKN.ComplexShell.Tests.ofGamma

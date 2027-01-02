/-
Model ID: GPT-6 (exact ID unavailable)
A clopen middle-coordinate chart, the integral over its unipotent
fibers, and specialization of the full height test.
-/
import PolynomialForm
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace BKN.ComplexShell
open BKN.LocalFactors BKN.Faces
open MeasureTheory Set Filter Topology
variable {D : Datum factors} (m : Chart D) (i : D.I)

structure Cell where
  locus : Set (m.Y D.origin)
  clopen : IsClopen locus
  mid : locus → m.Y i
  continuous : Continuous mid
  U : Type
  meas : MeasurableSpace U
  mu : @Measure U meas
  embed : U → D.X i → D.X D.origin
  density : D.X i → ℂ
  onFace : Set (D.X i)
  membership : ∀ u x, m.includePt _ (embed u x) ∈ locus ↔ x ∈ onFace
  restrict : ∀ u x h, mid ⟨m.includePt _ (embed u x),h⟩ = m.includePt i x

attribute [instance] Cell.meas
namespace Cell
variable {m i} (c : Cell m i)

def term (f : D.X D.origin → ℂ) (x : D.X i) :=
  c.density x * ∫ u, f (c.embed u x) ∂c.mu

def pick (p : D.X i → ℂ) := c.onFace.indicator p

def fixed (p : D.X i → ℂ) := ∀ x, x ∉ c.onFace → p x = 0

def pull (h : m.Y i → ℂ) (x : m.Y D.origin) : ℂ := by
  classical
  exact if e : x ∈ c.locus then h (c.mid ⟨x,e⟩) else 0


theorem inside (h : m.Y i → ℂ) (x : c.locus) : c.pull h x = h (c.mid x) :=
  dif_pos x.prop

theorem outside (h : m.Y i → ℂ) {x} (hx : x ∉ c.locus) :
    c.pull h x = 0 := dif_neg hx

theorem lc (h : m.Y i → ℂ) (hh : IsLocallyConstant h) : IsLocallyConstant (c.pull h) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr (fun x => ?_)
  by_cases hx : x ∈ c.locus
  · let a : c.locus := ⟨x,hx⟩
    let S := (h ∘ c.mid) ⁻¹' {h (c.mid a)}
    have ho : IsOpen S := IsLocallyConstant.iff_isOpen_fiber.mp (hh.comp_continuous c.continuous) _
    have hi := c.clopen.isOpen.isOpenEmbedding_subtypeVal.isOpenMap S ho
    have ha : x ∈ (Subtype.val '' S) := ⟨a,rfl,rfl⟩
    filter_upwards [hi.mem_nhds ha] with y hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact (c.inside h z).trans ((show h (c.mid z) = h (c.mid a) from hz).trans (c.inside h a).symm)
  filter_upwards [c.clopen.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact (c.outside h hy).trans (c.outside h hx).symm

open scoped Classical in
theorem eval (h : m.Y i → ℂ) (u : c.U) (x : D.X i) :
    c.pull h (m.includePt _ (c.embed u x)) = c.pick (fun y => h (m.includePt i y)) x :=
  if hx : x ∈ c.onFace then
    let z := (c.membership u x).mpr hx
    (c.inside h ⟨_,z⟩).trans ((congrArg h (c.restrict u x z)).trans
      (Set.indicator_of_mem hx (fun y => h (m.includePt i y))).symm)
  else
    (c.outside h (fun e => hx ((c.membership u x).mp e))).trans
      (Set.indicator_of_notMem hx (fun y => h (m.includePt i y))).symm

def lifted (h : m.Y i → ℂ) := fun g => c.pull h (m.includePt _ g)

theorem integral (h : m.Y i → ℂ) (f : D.X D.origin → ℂ) :
    c.term (D.product (c.lifted h) f) =
      D.product (fun x => h (m.includePt i x)) (c.pick (c.term f)) := by
  funext x
  change c.density x * (∫ u, c.pull h (m.includePt _ (c.embed u x)) * f (c.embed u x) ∂c.mu) = h (m.includePt i x) * c.pick (c.term f) x
  simp only [c.eval, integral_const_mul]
  by_cases hx : x ∈ c.onFace
  · simp only [pick, Set.indicator_of_mem hx, term]
    ring
  simp [pick, hx]

theorem lift {h : D.X i → ℂ} (hh : D.LC i h) :
    ∃ H, D.LC D.origin H ∧ ∀ f, c.fixed (c.term (D.product H f)) ∧
      c.term (D.product H f) = D.product h (c.pick (c.term f)) :=
  let ⟨h',hc,e⟩ := (m.restrict _ h).mp hh
  let a := fun f => (c.integral h' f).trans
    (congrArg (fun b => D.product b (c.pick (c.term f))) (funext e))
  ⟨c.lifted h',(m.restrict _ _).mpr ⟨c.pull h',c.lc h' hc, fun _ => rfl⟩,
    fun f => ⟨fun x hx => (congrFun (a f) x).trans
      ((congrArg (h x * ·) (Set.indicator_of_notMem hx (c.term f))).trans (mul_zero _)),a f⟩⟩

end Cell

/-- The full height expansion has no negative heights here.
After multiplying by the full inverse polynomial it is polynomial
in the grading variable. -/
def FullRow (l : List ℂˣ) (f : ℕ → ℂ) :=
  ∃ (w : List Weighted) (s : DoubleSeries) (P : Polynomial Series), keep w = l ∧
    constant s = gen f ∧ liftDet w * s = P

theorem specialize {l f} (u : FullRow l f) : factors.Clear l f :=
  let ⟨w,s,P,e,c,eq⟩ := u
  let z := congrArg constant eq
  (clear_iff l f).mpr ⟨P.map PowerSeries.constantCoeff,
    by rw [←e,←c,←project,←map_mul,z,Polynomial.polynomial_map_coe,constant]⟩

/-- Full determinant data before restricting to height zero.
For the special input the equation is for the full bi-graded ratio.
All active-factor coefficients have to be matched on its support. -/
structure Ambient (Q : ℂˣ) where
  scaleQ : D.scale.q = (Q * ·)
  cell : ∀ i, Cell m i
  residual : ∀ i h, D.Res i h → D.LC i h
  bounds : ∀ i f, spectral D D.origin f → (cell i).fixed ((cell i).term f) →
    D.Basic i ((cell i).term f)
  full : ∀ i f, spectral D D.origin f → (cell i).fixed ((cell i).term f) →
    ∀ t v, FullRow (D.roots i t) (D.shell i t v ((cell i).term f))
  sample : ∀ i t, ∃ f, spectral D D.origin f ∧ ∃ (v : D.V i t)
      (l : List Weighted) (s : DoubleSeries),
    keep l = D.scale.base (D.blocks i t) ∧
    liftDet l * s = liftDet (scaled Q l) ∧
    ∀ n, D.shell i t v ((cell i).pick ((cell i).term f)) n =
         PowerSeries.coeff 0 (PowerSeries.coeff n s)
  matchCoeff : ∀ i t r, D.Share i t r → ∀ f, spectral D D.origin f → ∀ v,
    Span ops (fun u => ∃ h, D.Res i h ∧ ∃ w, ∀ n,
      D.shell i r w (D.product h ((cell i).pick ((cell i).term f))) n = u n)
      (D.shell i t v ((cell i).pick ((cell i).term f)))

namespace Ambient
variable {m} {Q : ℂˣ} (a : Ambient m Q)

def detection : D.Detection euler where
  C i := (a.cell i).term
  Pick i := (a.cell i).pick
  selected i := (a.cell i).fixed
  slice := fun i f hf c =>
    let p := (spectral_iff D D.origin f).mpr hf
    ⟨a.bounds i f p c,fun t v => specialize (a.full i f p c t v)⟩
  lift := fun i h hh =>
    let ⟨H,hH,u⟩ := (a.cell i).lift (a.residual i h hh)
    ⟨H,hH,fun f => ⟨(u f).1,fun t v => congrFun (congrArg (D.shell i t v) (u f).2)⟩⟩
  realize := fun i t => by
    obtain ⟨f,hf,v,l,s,h,e,g⟩ := a.sample i t
    refine ⟨f,(spectral_iff D _ _).mp hf,v,?_⟩
    have z := zeroEquation Q l s e _ g
    rw [h,←a.scaleQ] at z
    exact z
  matchCoeff := fun i t r h f hf => a.matchCoeff i t r h f ((spectral_iff D _ _).mpr hf)

include a

theorem necessary (loc : Local m D.origin) : equalPolys D :=
  (equal_iff D).mpr (a.detection.necessary ((local_iff m _).mp loc))

theorem criterion {b : D.Rows} {w : WeightPass.System}
    (p : D.Interpolation) (r : Reduction b w) :
    Local m D.origin ↔ equalPolys D :=
  ⟨a.necessary,sufficient m b r p⟩

end Ambient
end BKN.ComplexShell

#print axioms BKN.ComplexShell.Cell.lc
#print axioms BKN.ComplexShell.Cell.integral
#print axioms BKN.ComplexShell.specialize
#print axioms BKN.ComplexShell.Ambient.necessary
#print axioms BKN.ComplexShell.Ambient.criterion

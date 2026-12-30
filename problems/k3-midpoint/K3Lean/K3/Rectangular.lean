import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Morera's theorem from two real flux identities on oriented rectangles. -/

open Complex Set MeasureTheory
open scoped Interval Topology
noncomputable section
namespace K3.Rectangular

def field (f g : ℝ → ℝ → ℝ) (z : ℂ) : ℂ :=
  (f z.re z.im : ℂ) + (g z.re z.im : ℂ) * I

structure Flux (f g : ℝ → ℝ → ℝ) (l r b t : ℝ) : Prop where
  fc : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Ioo l r ×ˢ Ioo b t)
  gc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ioo l r ×ˢ Ioo b t)
  first : ∀ {x y u v : ℝ}, l < x → x ≤ y → y < r → b < u → u ≤ v → v < t →
    (∫ q in u..v, f y q - f x q) = ∫ p in x..y, g p v - g p u
  second : ∀ {x y u v : ℝ}, l < x → x ≤ y → y < r → b < u → u ≤ v → v < t →
    (∫ q in u..v, g y q - g x q) = -(∫ p in x..y, f p v - f p u)

variable {f g : ℝ → ℝ → ℝ} {l r b t x y u v : ℝ}

@[simp] theorem field_re (z : ℂ) : (field f g z).re = f z.re z.im := by simp [field]
@[simp] theorem field_im (z : ℂ) : (field f g z).im = g z.re z.im := by simp [field]

/-- The real flux equations with arbitrary orientations of the two intervals. -/
def balance (f g : ℝ → ℝ → ℝ) (x y u v : ℝ) : Prop :=
  (∫ q in u..v, f y q - f x q) = (∫ p in x..y, g p v - g p u) ∧
  (∫ q in u..v, g y q - g x q) = -(∫ p in x..y, f p v - f p u)

theorem balance.swapX (h : balance f g x y u v) : balance f g y x u v := by
  have hf (q : ℝ) : f x q - f y q = -(f y q - f x q) := (neg_sub _ _).symm
  have hg (q : ℝ) : g x q - g y q = -(g y q - g x q) := (neg_sub _ _).symm
  simp only [balance, hf, hg, intervalIntegral.integral_neg,
    intervalIntegral.integral_symm x y, h.1, h.2, and_self]

theorem balance.swapY (h : balance f g x y u v) : balance f g x y v u := by
  have hf (p : ℝ) : f p u - f p v = -(f p v - f p u) := (neg_sub _ _).symm
  have hg (p : ℝ) : g p u - g p v = -(g p v - g p u) := (neg_sub _ _).symm
  simp only [balance, hf, hg, intervalIntegral.integral_neg,
    intervalIntegral.integral_symm u v, h.1, h.2, and_self]

namespace Flux
variable (H : Flux f g l r b t)
include H

theorem oriented (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hu : u ∈ Ioo b t) (hv : v ∈ Ioo b t) : balance f g x y u v := by
  have base {a c d e : ℝ} (ha : l < a) (hac : a ≤ c) (hc : c < r)
      (hd : b < d) (hde : d ≤ e) (he : e < t) : balance f g a c d e :=
    ⟨H.first ha hac hc hd hde he, H.second ha hac hc hd hde he⟩
  rcases le_total x y with h|h <;> rcases le_total u v with k|k
  · exact base hx.1 h hy.2 hu.1 k hv.2
  · exact (base hx.1 h hy.2 hv.1 k hu.2).swapY
  · exact (base hy.1 h hx.2 hu.1 k hv.2).swapX
  · exact (base hy.1 h hx.2 hv.1 k hu.2).swapX.swapY

theorem continuous : ContinuousOn (field f g) (Ioo l r ×ℂ Ioo b t) := by
  let h := fun z : ℂ => (z.re, z.im)
  have hc : ContinuousOn h (Ioo l r ×ℂ Ioo b t) :=
    (continuous_re.prodMk continuous_im).continuousOn
  have hm : MapsTo h (Ioo l r ×ℂ Ioo b t) (Ioo l r ×ˢ Ioo b t) := fun _ hz => hz
  exact (continuous_ofReal.comp_continuousOn (H.fc.comp hc hm)).add
    ((continuous_ofReal.comp_continuousOn (H.gc.comp hc hm)).mul continuousOn_const)

theorem horizontal (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) (hu : u ∈ Ioo b t) :
    IntervalIntegrable (fun p : ℝ => field f g (p + u * I)) volume x y := by
  have hm : MapsTo (fun p : ℝ => (p : ℂ) + u * I) [[x,y]] (Ioo l r ×ℂ Ioo b t) := by
    intro p hp
    simp [mem_reProdIm, ordConnected_Ioo.uIcc_subset hx hy hp, hu]
  exact (H.continuous.comp (by fun_prop) hm).intervalIntegrable

theorem vertical (hx : x ∈ Ioo l r) (hu : u ∈ Ioo b t) (hv : v ∈ Ioo b t) :
    IntervalIntegrable (fun q : ℝ => field f g (x + q * I)) volume u v := by
  have hm : MapsTo (fun q : ℝ => (x : ℂ) + q * I) [[u,v]] (Ioo l r ×ℂ Ioo b t) := by
    intro q hq
    simp [mem_reProdIm, hx, ordConnected_Ioo.uIcc_subset hu hv hq]
  exact (H.continuous.comp (by fun_prop) hm).intervalIntegrable

end Flux

theorem int_re {F : ℝ → ℂ} (h : IntervalIntegrable F volume x y) :
    (∫ p in x..y, F p).re = ∫ p in x..y, (F p).re :=
  (reCLM.intervalIntegral_comp_comm h).symm

theorem int_im {F : ℝ → ℂ} (h : IntervalIntegrable F volume x y) :
    (∫ p in x..y, F p).im = ∫ p in x..y, (F p).im :=
  (imCLM.intervalIntegral_comp_comm h).symm

namespace Flux
variable (H : Flux f g l r b t)
include H

theorem complex_flux (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r)
    (hu : u ∈ Ioo b t) (hv : v ∈ Ioo b t) :
    I * (∫ q : ℝ in u..v, field f g (y + q * I) - field f g (x + q * I)) =
      ∫ p : ℝ in x..y, field f g (p + v * I) - field f g (p + u * I) := by
  have h₁ := (H.vertical hy hu hv).sub (H.vertical hx hu hv)
  have h₂ := (H.horizontal hx hy hv).sub (H.horizontal hx hy hu)
  have he := H.oriented hx hy hu hv
  apply Complex.ext
  · rw [I_mul_re, int_im h₁, int_re h₂]
    simpa using congrArg Neg.neg he.2
  · rw [I_mul_im, int_re h₁, int_im h₂]
    simpa using he.1

theorem conservative : IsConservativeOn (field f g) (Ioo l r ×ℂ Ioo b t) := by
  intro z w hzw
  have hz : z.re ∈ Ioo l r ∧ z.im ∈ Ioo b t :=
    hzw (show z ∈ Rectangle z w from ⟨left_mem_uIcc,left_mem_uIcc⟩)
  have hw : w.re ∈ Ioo l r ∧ w.im ∈ Ioo b t :=
    hzw (show w ∈ Rectangle z w from ⟨right_mem_uIcc,right_mem_uIcc⟩)
  have h := H.complex_flux hz.1 hw.1 hz.2 hw.2
  rw [intervalIntegral.integral_sub (H.vertical hw.1 hz.2 hw.2) (H.vertical hz.1 hz.2 hw.2),
    intervalIntegral.integral_sub (H.horizontal hz.1 hw.1 hw.2) (H.horizontal hz.1 hw.1 hz.2),
    mul_sub] at h
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq, smul_eq_mul, smul_eq_mul]
  linear_combination h

theorem holomorphic : DifferentiableOn ℂ (field f g) (Ioo l r ×ℂ Ioo b t) :=
  (isConservativeOn_and_continuousOn_iff_isDifferentiableOn
    (isOpen_Ioo.reProdIm isOpen_Ioo)).mp ⟨H.conservative, H.continuous⟩

theorem differentiable {z : ℂ} (hx : z.re ∈ Ioo l r) (hy : z.im ∈ Ioo b t) :
    DifferentiableAt ℂ (field f g) z :=
  H.holomorphic.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
    (show z ∈ Ioo l r ×ℂ Ioo b t from ⟨hx,hy⟩))

theorem partials (hx : x ∈ Ioo l r) (hy : y ∈ Ioo b t) :
    ∃ a c : ℝ, HasDerivAt (fun u => f u y) a x ∧ HasDerivAt (g x) a y ∧
    HasDerivAt (fun u => g u y) c x ∧ HasDerivAt (f x) (-c) y := by
  let z : ℂ := x + y * I
  let d := deriv (field f g) z
  have hd : HasDerivAt (field f g) d z :=
    (H.differentiable (z := z) (by simpa [z]) (by simpa [z])).hasDerivAt
  have ha : HasDerivAt (fun u : ℝ => (u : ℂ) + y * I) 1 x :=
    (hasDerivAt_id' x).ofReal_comp.add_const _
  have hb : HasDerivAt (fun v : ℝ => (x : ℂ) + v * I) I y := by
    simpa using (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x : ℂ))
  have h₁ := hd.comp x ha
  have h₂ := hd.comp y hb
  refine ⟨d.re, d.im, ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using reCLM.hasFDerivAt.comp_hasDerivAt x h₁
  · simpa [Function.comp_def] using imCLM.hasFDerivAt.comp_hasDerivAt y h₂
  · simpa [Function.comp_def] using imCLM.hasFDerivAt.comp_hasDerivAt x h₁
  · simpa [Function.comp_def] using reCLM.hasFDerivAt.comp_hasDerivAt y h₂

end Flux

/-! A continuous field holomorphic on the two sides of the vertical axis
is holomorphic on the whole open set. The interval integrals on the cut
cancel and the boundary requires no differentiability assumption. -/

variable {F : ℂ → ℂ} {D : Set ℂ}

private def loop (F : ℂ → ℂ) (x y u v : ℝ) : ℂ :=
  (∫ p : ℝ in x..y, F (p + u * I)) - (∫ p : ℝ in x..y, F (p + v * I)) +
    I • (∫ q : ℝ in u..v, F (y + q * I)) - I • (∫ q : ℝ in u..v, F (x + q * I))

private theorem loop_vanish
    (hc : ContinuousOn F D) (hd : ∀ z ∈ D, z.re ≠ 0 → DifferentiableAt ℂ F z)
    (hs : [[x,y]] ×ℂ [[u,v]] ⊆ D) (hn : 0 ∉ uIoo x y) :
    loop F x y u v = 0 := by
  apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
    ⟨x,u⟩ ⟨y,v⟩ (hc.mono hs)
  intro z hz
  have hx : z.re ∈ uIoo x y := hz.1
  have hy : z.im ∈ uIoo u v := hz.2
  have hzD : z ∈ D := hs ⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy⟩
  exact (hd z hzD (fun h => hn (h ▸ hx))).differentiableWithinAt

private theorem cut_loop (hc : ContinuousOn F D) (hs : [[x,y]] ×ℂ [[u,v]] ⊆ D)
    (h : 0 ∈ [[x,y]]) :
    loop F x y u v = loop F x 0 u v + loop F 0 y u v := by
  have horizontal (a : ℝ) (ha : a ∈ [[u,v]]) :
      ContinuousOn (fun p : ℝ => F (p + a * I)) [[x,y]] := by
    refine hc.comp (f := fun p : ℝ => (p : ℂ) + a * I) (by fun_prop) ?_
    intro p hp
    exact hs (by simp [mem_reProdIm, hp, ha])
  have split (a : ℝ) (ha : a ∈ [[u,v]]) :
      (∫ p : ℝ in x..y, F (p + a * I)) =
        (∫ p : ℝ in x..0, F (p + a * I)) + (∫ p : ℝ in 0..y, F (p + a * I)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((horizontal a ha).mono (uIcc_subset_uIcc_left h)).intervalIntegrable
      ((horizontal a ha).mono (uIcc_subset_uIcc_right h)).intervalIntegrable).symm
  unfold loop
  rw [split u left_mem_uIcc,split v right_mem_uIcc]
  abel

theorem glue (ho : IsOpen D) (hc : ContinuousOn F D)
    (hd : ∀ z ∈ D, z.re ≠ 0 → DifferentiableAt ℂ F z) : DifferentiableOn ℂ F D := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_,hc⟩
  intro z w h
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  change loop F z.re w.re z.im w.im = 0
  by_cases h0 : 0 ∈ uIoo z.re w.re
  · have ha : 0 ∈ [[z.re,w.re]] := Ioo_subset_Icc_self h0
    have hl : [[z.re,0]] ×ℂ [[z.im,w.im]] ⊆ D :=
      fun _ hp => h ⟨uIcc_subset_uIcc_left ha hp.1,hp.2⟩
    have hr : [[0,w.re]] ×ℂ [[z.im,w.im]] ⊆ D :=
      fun _ hp => h ⟨uIcc_subset_uIcc_right ha hp.1,hp.2⟩
    rw [cut_loop hc h ha,loop_vanish hc hd hl right_notMem_uIoo,
      loop_vanish hc hd hr left_notMem_uIoo,add_zero]
  exact loop_vanish hc hd h h0

open scoped ComplexConjugate

/-- Reflection about the imaginary axis in both the source and the range. -/
def reflect (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.re then F z else -conj (F (conj (-z)))

theorem reflect_eq (F : ℂ → ℂ) {z : ℂ} (hz : 0 ≤ z.re) : reflect F z = F z :=
  ite_eq_left hz

theorem reflect_continuous (hr : 0 < r)
    (hc : ContinuousOn F (Ico 0 r ×ℂ Ioo (-b) b))
    (hz : ∀ z ∈ Ico 0 r ×ℂ Ioo (-b) b, z.re = 0 → (F z).re = 0) :
    ContinuousOn (reflect F) (Ioo (-r) r ×ℂ Ioo (-b) b) := by
  unfold reflect
  apply ContinuousOn.if
  · intro z h
    have hzre : 0 = z.re := frontier_le_subset_eq continuous_const continuous_re h.2
    have hzF := hz z ⟨⟨hzre.le,hzre.symm.trans_lt hr⟩,h.1.2⟩ hzre.symm
    have he : conj (-z) = z := by apply Complex.ext <;> simp [← hzre]
    rw [he]
    apply Complex.ext <;> simp [hzF]
  · refine hc.mono ?_
    intro z h
    have hl : 0 ≤ z.re := (isClosed_le continuous_const continuous_re).closure_subset h.2
    exact ⟨⟨hl,h.1.1.2⟩,h.1.2⟩
  · have hs : closure {z : ℂ | ¬ 0 ≤ z.re} ⊆ {z : ℂ | z.re ≤ 0} :=
      closure_minimal (fun _ h => (lt_of_not_ge h).le) (isClosed_le continuous_re continuous_const)
    refine (continuous_conj.comp_continuousOn
      (hc.comp (f := fun z : ℂ => conj (-z)) (by fun_prop) ?_)).neg
    intro z h
    have hle : z.re ≤ 0 := hs h.2
    exact ⟨by simpa using And.intro (neg_nonneg.mpr hle) (neg_lt.mp h.1.1.1),
      by simpa using h.1.2⟩

theorem reflect_holomorphic (hr : 0 < r)
    (hc : ContinuousOn F (Ico 0 r ×ℂ Ioo (-b) b))
    (hd : DifferentiableOn ℂ F (Ioo 0 r ×ℂ Ioo (-b) b))
    (hz : ∀ z ∈ Ico 0 r ×ℂ Ioo (-b) b, z.re = 0 → (F z).re = 0) :
    DifferentiableOn ℂ (reflect F) (Ioo (-r) r ×ℂ Ioo (-b) b) := by
  refine glue (isOpen_Ioo.reProdIm isOpen_Ioo) (reflect_continuous hr hc hz) ?_
  intro z h hne
  have hf (w : ℂ) (hw : w ∈ Ioo 0 r ×ℂ Ioo (-b) b) : DifferentiableAt ℂ F w :=
    hd.differentiableAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw)
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · have hw : conj (-z) ∈ Ioo 0 r ×ℂ Ioo (-b) b :=
      ⟨by simpa using And.intro (neg_pos.mpr hneg) (neg_lt.mp h.1.1),by simpa using h.2⟩
    have hg : DifferentiableAt ℂ (conj ∘ F ∘ conj) (-z) :=
      differentiableAt_conj_conj_iff.mpr (hf _ hw)
    have hd' : DifferentiableAt ℂ (fun w : ℂ => -conj (F (conj (-w)))) z :=
      (hg.comp z (differentiableAt_id.neg)).neg
    apply hd'.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds
      (show z ∈ {w : ℂ | w.re < 0} from hneg)] with w hw
    exact ite_eq_right (not_le.mpr hw)
  · apply (hf z ⟨⟨hpos,h.1.2⟩,h.2⟩).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show z ∈ {w : ℂ | 0 < w.re} from hpos)] with w hw
    exact reflect_eq F (le_of_lt hw)

/-- Schwarz reflection for a field with zero real trace on a vertical edge. -/
theorem schwarz (hr : 0 < r)
    (hc : ContinuousOn F (Ico 0 r ×ℂ Ioo (-b) b))
    (hd : DifferentiableOn ℂ F (Ioo 0 r ×ℂ Ioo (-b) b))
    (hz : ∀ z ∈ Ico 0 r ×ℂ Ioo (-b) b, z.re = 0 → (F z).re = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Ioo (-r) r ×ℂ Ioo (-b) b) ∧
    ∀ z ∈ Ico 0 r ×ℂ Ioo (-b) b, G z = F z :=
  ⟨reflect F, reflect_holomorphic hr hc hd hz, fun _ h => reflect_eq _ h.1.1⟩

end K3.Rectangular

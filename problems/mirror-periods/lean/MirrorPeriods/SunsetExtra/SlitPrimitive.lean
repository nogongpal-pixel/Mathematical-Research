module

public import MirrorPeriods.SunsetExtra.DescendantData

/-!
# Holomorphic primitives on the normalized slit plane
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Metric
variable {z a : ℂ} {f g : ℂ → ℂ}

/-- Disks touching the ray at 1. A nonpositive real part of the center
ensures that zero lies in the disk. -/
def touching (a : ℂ) := ball a ‖1-a‖

private theorem mem_touching :
    z ∈ touching a ↔ z.re^2 + z.im^2 < 1 + 2*(a.re*(z.re-1)+a.im*z.im) := by
  rw [touching,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  constructor <;> intro h <;> linarith

private theorem touching_zero (ha : a.re ≤ 0) : (0:ℂ) ∈ touching a := by
  rw [mem_touching]
  simp only [Complex.zero_re,Complex.zero_im]
  linarith

private theorem touching_subset (ha : a.re ≤ 0) : touching a ⊆ sourceDomain := by
  intro z hz
  rw [mem_touching] at hz
  simp only [sourceDomain,Set.mem_ofPred_eq,Complex.mem_slitPlane_iff,
    Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  by_contra! h
  rw [show z.im=0 by linarith [h.2]] at hz
  nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (show 0 ≤ z.re-1 by linarith [h.1]),h.2]

private theorem touching_cover (hz : z ∈ sourceDomain) :
    ∃ a : ℂ, a.re ≤ 0 ∧ z ∈ touching a := by
  simp only [sourceDomain,Set.mem_ofPred_eq,Complex.mem_slitPlane_iff,
    Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im] at hz
  by_cases h : z.im = 0
  · have hr : z.re < 1 := by simpa [h] using hz
    rcases le_total z.re 0 with h'|h'
    · exact ⟨z,h',mem_touching.mpr (by rw [h]; nlinarith)⟩
    refine ⟨0,le_rfl,mem_touching.mpr ?_⟩
    simp only [Complex.zero_re,Complex.zero_im,h]
    nlinarith
  refine ⟨⟨0,(z.re^2+z.im^2)/z.im⟩,le_rfl,mem_touching.mpr ?_⟩
  simp only [zero_mul,zero_add,div_mul_cancel₀ _ h]
  nlinarith

theorem primitive_eq {S : Set ℂ} (hs : Convex ℝ S) {x z : ℂ} (hx : x ∈ S) (hz : z ∈ S)
    (he : f x = g x) {d : ℂ → ℂ}
    (hf : ∀ t ∈ S, HasDerivAt f (d t) t)
    (hg : ∀ t ∈ S, HasDerivAt g (d t) t) :
    f z = g z := by
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => ((hf t ht).sub (hg t ht)).hasDerivWithinAt)
    (C := 0) (by intros; simp) hx hz
  simpa [he,sub_eq_zero] using h

def hasPrimitiveAt (f : ℂ → ℂ) (z : ℂ) (g : ℂ → ℂ) :=
  ∃ a : ℂ, a.re ≤ 0 ∧ z ∈ touching a ∧ g 0 = 0 ∧
    ∀ t ∈ touching a, HasDerivAt g (f t) t

private theorem hasPrimitiveAt_unique {h : ℂ → ℂ}
    (hg : hasPrimitiveAt f z g) (hh : hasPrimitiveAt f z h) :
    g z = h z := by
  obtain ⟨a,ha,hz,h₁,h₂⟩ := hg
  obtain ⟨b,hb,hz',h₃,h₄⟩ := hh
  exact primitive_eq ((convex_ball a _).inter (convex_ball b _)) ⟨touching_zero ha,touching_zero hb⟩
    ⟨hz,hz'⟩ (h₁.trans h₃.symm) (fun t ht => h₂ t ht.1) (fun t ht => h₄ t ht.2)

private theorem hasPrimitiveAt_exists (hf : DifferentiableOn ℂ f sourceDomain)
    (hz : z ∈ sourceDomain) : ∃ g, hasPrimitiveAt f z g := by
  obtain ⟨a,ha,hz⟩ := touching_cover hz
  obtain ⟨g,h₀,hg⟩ := (hf.mono (touching_subset ha)).isExactOn_ball.with_val_at 0 0
  exact ⟨g,a,ha,hz,h₀,hg⟩

/-- A canonical antiderivative vanishing at the origin. -/
def slitPrimitive (f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ g, hasPrimitiveAt f z g then h.choose z else 0

private theorem slitPrimitive_eq (hg : hasPrimitiveAt f z g) :
    slitPrimitive f z = g z := by
  have h : ∃ g, hasPrimitiveAt f z g := ⟨g,hg⟩
  rw [slitPrimitive,dite_eq_left h]
  exact hasPrimitiveAt_unique h.choose_spec hg

theorem slitPrimitive_zero (f : ℂ → ℂ) : slitPrimitive f 0 = 0 := by
  unfold slitPrimitive
  split
  · rename_i h; obtain ⟨a,_,_,h₀,_⟩ := h.choose_spec; exact h₀
  rfl

theorem slitPrimitive_deriv (hf : DifferentiableOn ℂ f sourceDomain)
    (hz : z ∈ sourceDomain) :
    HasDerivAt (slitPrimitive f) (f z) z := by
  obtain ⟨g,a,ha,hz,h₀,hg⟩ := hasPrimitiveAt_exists hf hz
  apply (hg z hz).congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht
  exact slitPrimitive_eq (g := g) ⟨a,ha,ht,h₀,hg⟩

theorem slitPrimitive_analytic (hf : DifferentiableOn ℂ f sourceDomain) :
    AnalyticOnNhd ℂ (slitPrimitive f) sourceDomain := by
  have h : DifferentiableOn ℂ (slitPrimitive f) sourceDomain :=
    fun _ hz => (slitPrimitive_deriv hf hz).differentiableAt.differentiableWithinAt
  exact fun _ hz => h.analyticAt (sourceDomain_open.mem_nhds hz)

end MirrorPeriods.Sunset

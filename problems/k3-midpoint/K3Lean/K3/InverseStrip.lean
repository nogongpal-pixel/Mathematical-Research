import K3.Mirror

/-! Continuous inversion of the tangential slope, uniformly in the normal
coordinate. Both variables are real and the chart contains the boundary. -/
open Set
open scoped Classical
noncomputable section
namespace K3.Partial

def I := Icc (0:ℝ) (1/8)
def J := Icc (-(1/8):ℝ) (1/8)
def band (η : ℝ) := Icc (-η) η

theorem I_zero : 0 ∈ I := by norm_num [I]
theorem J_zero : 0 ∈ J := by norm_num [J]

structure Slope (v : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous (fun z : ℝ × ℝ => v z.1 z.2)
  inc : ∀ u ∈ I, StrictMonoOn (v u) J
  zero : ∀ u ∈ I, v u 0 = 0

variable {v : ℝ → ℝ → ℝ}

def inv (v : ℝ → ℝ → ℝ) (u w : ℝ) : ℝ :=
  if h : ∃ s ∈ J, v u s = w then h.choose else 0

theorem inv_mem (v : ℝ → ℝ → ℝ) (u w : ℝ) : inv v u w ∈ J := by
  unfold inv
  split
  · rename_i h
    exact h.choose_spec.1
  exact J_zero

theorem Slope.uniform (H : Slope v) : ∃ η : ℝ, 0 < η ∧ ∀ u ∈ I, ∀ w ∈ band η,
    v u (inv v u w) = w := by
  let margin := fun u => min (-(v u (-(1/8)))) (v u (1/8))
  have hc (s : ℝ) : Continuous (fun u => v u s) :=
    H.cont.comp (continuous_id.prodMk continuous_const)
  have hm : Continuous margin := (hc _).neg.min (hc _)
  obtain ⟨u₀,hu₀,hmn⟩ := isCompact_Icc.exists_isMinOn (show I.Nonempty from ⟨0,I_zero⟩)
    hm.continuousOn
  have hL : -(1/8) ∈ J := by norm_num [J]
  have hR : 1/8 ∈ J := by norm_num [J]
  have hp : 0 < margin u₀ := by
    have hl := H.inc u₀ hu₀ hL J_zero (by norm_num)
    have hr := H.inc u₀ hu₀ J_zero hR (by norm_num)
    rw [H.zero u₀ hu₀] at hl hr
    exact lt_min (neg_pos.mpr hl) hr
  refine ⟨margin u₀,hp,?_⟩
  intro u hu w hw
  have hi := le_min_iff.mp (show margin u₀ ≤ margin u from hmn hu)
  have hw' : w ∈ Icc (v u (-(1/8))) (v u (1/8)) :=
    ⟨by linarith only [hw.1,hi.1],hw.2.trans hi.2⟩
  have hc' : Continuous (v u) := H.cont.comp (continuous_const.prodMk continuous_id)
  have hex : ∃ s ∈ J, v u s = w :=
    intermediate_value_Icc (by norm_num : -(1/8:ℝ) ≤ 1/8) hc'.continuousOn hw'
  rw [inv, dite_eq_left hex]
  exact hex.choose_spec.2

def Slope.width (H : Slope v) := H.uniform.choose

theorem Slope.pos (H : Slope v) : 0 < H.width := H.uniform.choose_spec.1

theorem Slope.right (H : Slope v) {u w : ℝ} (hu : u ∈ I) (hw : w ∈ band H.width) :
    v u (inv v u w) = w := H.uniform.choose_spec.2 u hu w hw

theorem Slope.inverse_cont (H : Slope v) :
    ContinuousOn (fun z : ℝ × ℝ => inv v z.1 z.2) (I ×ˢ band H.width) := by
  let K := I ×ˢ band H.width
  let f : K → J := fun z => ⟨inv v z.val.1 z.val.2, inv_mem _ _ _⟩
  have he : Function.graph f = {p : K × J | v p.1.val.1 p.2.val = p.1.val.2} := by
    ext ⟨z,r⟩
    change f z = r ↔ v z.val.1 r.val = z.val.2
    constructor
    · rintro rfl
      exact H.right z.property.1 z.property.2
    intro hr
    exact Subtype.ext ((H.inc _ z.property.1).injOn (f z).property r.property
      ((H.right z.property.1 z.property.2).trans hr.symm))
  have hc : Continuous f := by
    have : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
    apply continuous_of_isClosed_graph
    rw [he]
    apply isClosed_eq
    · exact H.cont.comp
        ((continuous_subtype_val.comp continuous_fst).fst.prodMk
          (continuous_subtype_val.comp continuous_snd))
    · exact (continuous_subtype_val.comp continuous_fst).snd
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hc)

end K3.Partial

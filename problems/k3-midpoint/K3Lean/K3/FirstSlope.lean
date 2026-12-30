import K3.FirstRow

/-! The slope of the first discrete row approaches the continuum slope.
The shared target is a true winner at the midpoint, so localization and
uniqueness of the limiting contact pin down its limit. -/
open Posture Set Filter
open scoped Topology
noncomputable section
namespace K3.FirstRow
open K3.Localization Convergence

def maximizingSite (r : ℕ) := Classical.choose (maximizing r)
def slope (r : ℕ) := score (maximizingSite r)

theorem maximizingSite_spec (r : ℕ) : eligible (maximizingSite r) ∧
    0 < slope r ∧ ∀ β : Point (degree (sample r)), eligible β → score β ≤ slope r :=
  Classical.choose_spec (maximizing r)

theorem slope_pos (r : ℕ) : 0 < slope r := (maximizingSite_spec r).2.1
theorem slope_lt (r : ℕ) : slope r < 1 := score_lt (maximizingSite_spec r).1

theorem slope_formula (r : ℕ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) (mesh (sample r))) :
    V (degree (sample r)) (Chart.bary u 0) = atMid (sample r) - slope r * u := by
  obtain ⟨ha,hp,hm⟩ := maximizingSite_spec r
  exact le_antisymm (median_upper ha ⟨hu.1,hu.2.trans (mesh_le ha)⟩)
    (median_lower hp.le (slope_lt r).le hm u)

def supportPoint (r : ℕ) : Boundary := target (slope_pos r).le (slope_lt r).le

theorem supportPoint_cell (r : ℕ) : supportPoint r ∈ cell weight (mid (sample r)) := by
  intro β
  rw [← pairing_coord, ← pairing_coord,mid_pair]
  have hb := U_le β (supportPoint r)
  unfold supportPoint at hb
  rw [target_support _ _ (maximizingSite_spec r).2.2] at hb
  change (0:ℝ)+0+atMid (sample r) ≤ _
  rw [zero_add,zero_add]
  exact hb

theorem supportPoint_shared (r : ℕ) : supportPoint r ∈ cell weight (maximizingSite r) := by
  intro β
  unfold supportPoint
  rw [← pairing_coord,← pairing_coord,pairing_target,
    (maximizingSite_spec r).1.1,mul_zero,add_zero,split_weight (maximizingSite_spec r).1]
  have hb := U_le β (supportPoint r)
  unfold supportPoint at hb
  rw [target_support _ _ (maximizingSite_spec r).2.2] at hb
  change slope r * coord (maximizingSite r) 2 +
      (atMid (sample r) - slope r * coord (maximizingSite r) 2) ≤ _
  rw [add_comm,sub_add_cancel]
  exact hb

theorem common_mid (n : ℕ) : site (mid n) = site (mid 0) := by
  apply SimplexBoundary.ext
  intro i
  rw [coe_site,coe_site,mid_coord,mid_coord]

theorem supportPoint_tendsto : Tendsto supportPoint atTop (𝓝 opposite) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let O : Set (Boundary × Boundary) :=
    Prod.fst ⁻¹' ({site (mid 0)} : Set Boundary)ᶜ ∪ Prod.snd ⁻¹' Metric.ball opposite ε
  have ho : IsOpen O := (isClosed_singleton.isOpen_compl.preimage continuous_fst).union
    (Metric.isOpen_ball.preimage continuous_snd)
  have hsub : contact ⊆ O := by
    rintro ⟨x,y⟩ hxy
    by_cases h : x = site (mid 0)
    · subst x
      have hy := contact_unique hxy (mid_contact 0)
      subst y
      exact Or.inr (Metric.mem_ball_self he)
    exact Or.inl h
  filter_upwards [(degree_tendsto.comp sample_tendsto).eventually
    (localize_weights ho hsub)] with r hr
  have hm : (site (mid (sample r)), supportPoint r) ∈ O :=
    @hr (inferInstanceAs (NeZero (degree (sample r)))) _ _ (supportPoint_cell r)
  exact hm.resolve_left (fun hn => hn (common_mid _))

theorem slope_tendsto : Tendsto slope atTop (𝓝 1) := by
  have hc : Continuous (fun z : Boundary => 2 * z 2) :=
    continuous_const.mul (SimplexBoundary.continuous_apply_coe _)
  have hh := (hc.tendsto opposite).comp supportPoint_tendsto
  rw [show 2*opposite 2 = 1 from by change (2:ℝ)*(1/2) = 1; norm_num] at hh
  refine hh.congr (fun r => ?_)
  change 2 * (slope r / 2) = slope r
  ring

end K3.FirstRow

import K3.FirstSlope

/-! An affine extension past the second row forces its central site to tie
with the midpoint on a set of positive area. -/
open Posture MeasureTheory Set
noncomputable section
namespace K3.FirstRow
open K3.Localization Convergence

def second (n : ℕ) : Point (degree n) :=
  Site.mk ![n,n,2,0] (mem_sites.mpr
    ⟨by norm_num [Fin.sum_univ_four,degree]; omega,⟨3,rfl⟩⟩)

theorem second_coord (n : ℕ) :
    coord (second n) = Chart.bary (coord (second n) 2) 0 := by
  have hs := coord_sum (second n)
  have h3 : coord (second n) 3 = 0 := by simp [coord,second]
  have h1 : coord (second n) 1 = coord (second n) 0 := rfl
  rw [Fin.sum_univ_four,h3,h1] at hs
  funext i
  fin_cases i <;> norm_num [Chart.bary] <;> linarith only [hs,h1,h3]

theorem distinct_cells {n : ℕ} {α β : Point (degree n)} (hne : α ≠ β) :
    ¬ cell weight α ⊆ cell weight β := by
  intro hs
  have hnull : μ (cell weight α ∩ cell weight β) = 0 := by
    rw [cell_scale,cell_scale]
    exact weight_noTies _ hne
  rw [inter_eq_self_of_subset_left hs] at hnull
  have hp : 0 < μ.real (cell weight α) := by rw [weight_volume]; positivity
  exact hp.ne' (by simp [Measure.real,hnull])

theorem score_row_bound {n : ℕ} {α : Point (degree n)} (ha : eligible α)
    (hp : 0 ≤ score α) (hm : ∀ β : Point (degree n), eligible β → score β ≤ score α) :
    α 2 ≤ 2 := by
  by_contra! hh
  let j := coord α 2
  let u := coord (second n) 2
  have hu : 0 ≤ u := (site (second n)).nonneg 2
  have hj : u < j := by
    apply (div_lt_div_iff_of_pos_right (show (0:ℝ) < degree n from scale_pos _)).mpr
    exact_mod_cast (show second n 2 < α 2 from hh)
  have he : weight (second n) = atMid n - score α * u := by
    rw [← V_grid,second_coord]
    exact le_antisymm (median_upper ha ⟨hu,hj.le⟩) (median_lower hp (score_lt ha).le hm u)
  have hne : second n ≠ mid n := fun h =>
    (show (2:ℕ) ≠ 0 by decide) (congrArg (fun α : Point (degree n) => α 2) h)
  apply distinct_cells hne
  intro z hz β
  let T := z 0 + z 1
  have hU : U (degree n) z = (1-u)*T + 2*u*z 2 + (atMid n - score α*u) := by
    rw [U_cell _ _ hz,he]
    exact congrArg (· + (atMid n - score α*u))
      ((congrArg (fun X => pairing X z) (second_coord n)).trans (median_pair u z))
  have hB := endpoint_bound ha z
  rw [split_weight ha] at hB
  change U (degree n) z ≤ (1-j)*T + 2*j*z 2 + (atMid n - score α*j) at hB
  have hn : 0 ≤ 2*z 2 - T - score α := by
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hj)
    linarith only [hU,hB]
  rw [← pairing_coord,← pairing_coord,mid_pair]
  change T + atMid n ≤ _
  linarith only [U_le β z,hU,mul_nonneg hu hn]

theorem row_bound (r : ℕ) : maximizingSite r 2 ≤ 2 := by
  obtain ⟨ha,hp,hm⟩ := maximizingSite_spec r
  exact score_row_bound ha hp.le hm

theorem first_or_second (r : ℕ) : maximizingSite r 2 = 1 ∨ maximizingSite r 2 = 2 := by
  have hi := row_bound r
  have hn : maximizingSite r 2 ≠ 0 := by
    intro he
    have hp := (maximizingSite_spec r).1.2
    rw [coord,he,Nat.cast_zero,zero_div] at hp
    exact lt_irrefl _ hp
  omega

end K3.FirstRow

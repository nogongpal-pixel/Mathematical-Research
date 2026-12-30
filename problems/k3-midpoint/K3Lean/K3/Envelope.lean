import K3.Core

/-! Actual min-cost potentials and their conjugates. -/
open Posture MeasureTheory
noncomputable section
namespace K3
namespace Convergence

variable {k m : ℕ}

def U (k : ℕ) (y : Boundary) : ℝ :=
  Laguerre.envelope (fun (α : Point k) z => pairing (coord α) z) weight y

def V (k : ℕ) (x : Ambient) : ℝ := ⨆ y : Boundary, U k y - pairing x y

theorem U_le (α : Point k) (y : Boundary) : U k y ≤ pairing (coord α) y + weight α :=
  Laguerre.envelope_le (c := fun a z => pairing (coord a) z) α y

theorem U_attain (k : ℕ) (y : Boundary) : ∃ α : Point k, U k y = pairing (coord α) y + weight α :=
  (Laguerre.exists_eq_envelope (c := fun (a : Point k) z => pairing (coord a) z)
    (v := weight) y).imp fun _ h => h.symm

theorem U_cell (α : Point k) (y : Boundary) (hy : y ∈ cell weight α) :
    U k y = pairing (coord α) y + weight α := by
  apply le_antisymm (U_le α y)
  apply le_ciInf
  intro β
  simp only [pairing_coord]
  exact hy β

theorem pairing_nonneg (α : Point k) (y : Boundary) : 0 ≤ pairing (coord α) y :=
  (pairing_coord α y).symm ▸ div_nonneg (cost_nonneg α y) (Nat.cast_nonneg k)

theorem pairing_bound [NeZero k] (α : Point k) (y : Boundary) : |pairing (coord α) y| ≤ 2 := by
  rw [abs_of_nonneg (pairing_nonneg α y), pairing_coord]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos k) : (0:ℝ) < k)).mpr (cost_le α y)

theorem coord_sum [NeZero k] (α : Point k) : ∑ i, coord α i = 1 := by
  simp only [coord, ← Finset.sum_div, ← Nat.cast_sum, α.sum_eq]
  exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne k))

theorem simplex_diff (x y z : Ambient) (hp : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    2 * (∑ i, x i * y i) - 2 * (∑ i, x i * z i) ≤ 2 * dist y z := by
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  calc
    _ ≤ ∑ i, x i * dist y z := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (Real.dist_eq _ _ ▸ dist_le_pi_dist y z i)) (hp i)
    _ = dist y z := by rw [← Finset.sum_mul, hs, one_mul]

theorem pairing_diff [NeZero k] (α : Point k) (y z : Boundary) :
    pairing (coord α) y - pairing (coord α) z ≤ 2 * dist y z :=
  simplex_diff (coord α) y z (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (coord_sum α)

theorem pairing_left (x x' : Ambient) (y : Boundary) :
    pairing x y - pairing x' y ≤ 2 * dist x x' := by
  simpa only [pairing, mul_comm (y _) _] using
    simplex_diff y x x' y.nonneg y.sum_eq_one

theorem U_diff (k : ℕ) [NeZero k] (y z : Boundary) :
    U k y - U k z ≤ 2 * dist y z :=
  (U_attain k z).elim fun α h => by
    linarith only [h, U_le α y, pairing_diff α y z]

theorem lip_of_diff {X : Type*} [MetricSpace X] (f : X → ℝ) {L : NNReal}
    (h : ∀ y z, f y - f z ≤ (L:ℝ) * dist y z) : LipschitzWith L f := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨h y z, by simpa only [dist_comm z y] using h z y⟩

theorem U_lipschitz (k : ℕ) [NeZero k] : LipschitzWith 2 (U k) :=
  lip_of_diff _ (by simpa using U_diff k)

theorem continuous_pairing (x : Ambient) : Continuous (pairing x) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (SimplexBoundary.continuous_apply_coe i))

theorem le_V (k : ℕ) [NeZero k] (x : Ambient) (y : Boundary) :
    U k y - pairing x y ≤ V k x :=
  le_ciSup (isCompact_range ((U_lipschitz k).continuous.sub
    (continuous_pairing x))).bddAbove y

theorem V_diff (k : ℕ) [NeZero k] (x z : Ambient) :
    V k x - V k z ≤ 2 * dist x z := by
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  intro y
  linarith only [le_V k z y, pairing_left z x y, dist_comm x z]

theorem V_lipschitz (k : ℕ) [NeZero k] : LipschitzWith 2 (V k) :=
  lip_of_diff _ (by simpa using V_diff k)

theorem U_nonneg (k : ℕ) [NeZero k] (y : Boundary) : 0 ≤ U k y :=
  (U_attain k y).elim fun α h => h.symm ▸ add_nonneg
    (pairing_nonneg α y) ((weight_spec k).2.1 α)

theorem U_zero (k : ℕ) [NeZero k] : ∃ y : Boundary, U k y = 0 := by
  obtain ⟨α, ha⟩ := (weight_spec k).2.2
  obtain ⟨i, hi⟩ := α.exists_eq_zero
  refine ⟨SimplexBoundary.vertex i, le_antisymm ((U_le α _).trans ?_) (U_nonneg k _)⟩
  simp [ha, pairing_coord, cost_vertex, hi]

theorem cell_active [NeZero k] (α : Point k) : (cell weight α).Nonempty := by
  have h : 0 < μ.real (cell weight α) := by
    rw [weight_volume]
    positivity
  apply nonempty_of_measure_ne_zero (μ := μ)
  exact fun hz => h.ne' (by simp [Measure.real, hz])

theorem V_grid [NeZero k] (α : Point k) : V k (coord α) = weight α := by
  obtain ⟨y, hy⟩ := cell_active α
  apply le_antisymm
  · exact ciSup_le fun z => sub_le_iff_le_add'.mpr (U_le α z)
  · refine le_trans ?_ (le_V k (coord α) y)
    rw [U_cell α y hy, add_sub_cancel_left]

/-- The zero minimum of U fixes the additive freedom in its conjugate. -/
theorem V_cross (k m : ℕ) [NeZero k] [NeZero m] {E : ℝ}
    (osc : ∀ y z, (U k y - U m y) - (U k z - U m z) ≤ E) (x : Ambient) :
    V k x - V m x ≤ E := by
  obtain ⟨z, hz⟩ := U_zero k
  apply sub_le_iff_le_add.mpr
  apply ciSup_le
  intro y
  linarith only [osc y z, hz, U_nonneg m z, le_V m x y]

theorem V_cross_abs (k m : ℕ) [NeZero k] [NeZero m] {E : ℝ}
    (osc : ∀ y z, |(U k y - U m y) - (U k z - U m z)| ≤ E) (x : Ambient) :
    |V k x - V m x| ≤ E :=
  abs_sub_le_iff.mpr ⟨V_cross k m (fun y z => (le_abs_self _).trans (osc y z)) x,
    V_cross m k (fun y z => by linarith only [(le_abs_self _).trans (osc z y)]) x⟩

def midPoint : Ambient := ![1/2,1/2,0,0]

theorem mid_coord (n : ℕ) : coord (mid n) = midPoint := by
  funext i
  change ((![n+1,n+1,0,0] i : ℕ) : ℝ) / degree n = midPoint i
  have hp : (0 : ℝ) < n + 1 := by positivity
  fin_cases i <;> simp [midPoint, degree] <;> field_simp

theorem atMid_eq (n : ℕ) : atMid n = V (degree n) midPoint :=
  (V_grid (mid n)).symm.trans (congrArg _ (mid_coord n))

/-- Total of the two complementary slackness errors, minimized on the first grid. -/
def loss (m : ℕ) (α : Point k) (y : Boundary) :=
  pairing (coord α) y + weight α - U k y +
    (pairing (coord α) y + V m (coord α) - U m y)

def gap (k m : ℕ) (y : Boundary) := ⨅ α : Point k, loss m α y

theorem gap_le (m : ℕ) (α : Point k) (y : Boundary) : gap k m y ≤ loss m α y :=
  ciInf_le (Set.finite_range _).bddBelow α

theorem gap_attain (k m : ℕ) (y : Boundary) : ∃ α : Point k, loss m α y = gap k m y :=
  Finite.ciInf_mem (fun α => loss m α y)

theorem feasible (k : ℕ) [NeZero k] (x : Ambient) (y : Boundary) :
    U k y ≤ pairing x y + V k x := sub_le_iff_le_add'.mp (le_V k x y)

theorem gap_nonneg (k m : ℕ) [NeZero m] (y : Boundary) : 0 ≤ gap k m y :=
  le_ciInf fun α => add_nonneg (sub_nonneg.mpr (U_le α y))
    (sub_nonneg.mpr (feasible m _ _))

theorem gap_diff (k m : ℕ) [NeZero k] [NeZero m] (y z : Boundary) :
    gap k m y - gap k m z ≤ 8 * dist y z := by
  obtain ⟨α, ha⟩ := gap_attain k m z
  have hy := gap_le m α y
  unfold loss at ha hy
  linarith only [hy, ha, pairing_diff α y z, U_diff k z y, U_diff m z y, dist_comm y z]

theorem gap_abs (k m : ℕ) [NeZero k] [NeZero m] (y z : Boundary) :
    |gap k m y - gap k m z| ≤ 8 * dist y z :=
  abs_sub_le_iff.mpr ⟨gap_diff k m y z, by rw [dist_comm]; exact gap_diff k m z y⟩

theorem gap_cont (k m : ℕ) [NeZero k] [NeZero m] : Continuous (gap k m) :=
  (show LipschitzWith 8 (gap k m) from lip_of_diff _ (by simpa using gap_diff k m)).continuous

theorem gap_on (m : ℕ) (α : Point k) (y : Boundary) (hy : y ∈ cell weight α) :
    gap k m y ≤ pairing (coord α) y + V m (coord α) - U m y := by
  apply (gap_le m α y).trans
  simp only [loss, U_cell α y hy, sub_self, zero_add, le_refl]

theorem gap_supports (k m : ℕ) [NeZero k] [NeZero m] {ε : ℝ}
    (h : ∀ y, gap k m y < ε) (y : Boundary) : ∃ x : Ambient,
    (∀ z, U k z ≤ U k y + (pairing x z - pairing x y) + ε) ∧
    (∀ z, U m z ≤ U m y + (pairing x z - pairing x y) + ε) ∧
    ∀ z, |pairing x z| ≤ 2 := by
  obtain ⟨α, hα⟩ := gap_attain k m y
  have hgap := hα.trans_lt (h y)
  unfold loss at hgap
  refine ⟨coord α, fun z => ?_, fun z => ?_, pairing_bound α⟩
  · linarith only [hgap, feasible m (coord α) y, U_le α z]
  · linarith only [hgap, U_le α y, feasible m (coord α) z]

end Convergence
end K3

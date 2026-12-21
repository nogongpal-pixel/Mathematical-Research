import LadderBox.Coordinates
import LadderBox.BlockJacobian

/-! Derivatives of all moving blocks in the change of coordinates. -/
noncomputable section
namespace LadderBox.Ordered
open Matrix Finset
open scoped Matrix

variable {n : ℕ} {a b c r h A B : V n} {d τ : ℝ}

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def op (M : Mat n) : V n →L[ℝ] V n := (Matrix.toLin' M).toContinuousLinearMap

@[simp] theorem op_apply (M : Mat n) (v : V n) : op M v = M *ᵥ v := rfl

@[simp] theorem op_det (M : Mat n) : (op M).det = M.det := by
  rw [op, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']

theorem jac_op (M : Mat n) (v : V n) : jac (fun x => M *ᵥ x) v = M.det := by
  change jac (op M) v = _
  rw [jac, (op M).hasFDerivAt.fderiv, op_det]

theorem inverse_deriv (hr : ∀ i, r i ≠ 0) :
    HasFDerivAt (fun x : V n => fun i => (x i)⁻¹)
      (op (-diagonal fun i => (r i ^ 2)⁻¹)) r := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hi := (hasDerivAt_inv (hr i)).comp_hasFDerivAt r (hasFDerivAt_apply (𝕜 := ℝ) i r)
  convert hi using 1
  ext z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, op_apply,
    neg_mulVec, Pi.neg_apply, mulVec_diagonal, ContinuousLinearMap.smul_apply, smul_eq_mul,
    neg_mul]

theorem potential_deriv (A B h : V n) (τ : ℝ) :
    HasFDerivAt (fun u => potential u B h τ) (op (chainSum (n+1) * diagonal h)) A := by
  let T := op (chainSum (n+1) * diagonal h)
  have he : (fun u => potential u B h τ) =
      (fun u => (1 : V n) + T (u + (B + fun _ => τ))) := by
    funext u i
    simp only [T, potential, Pi.add_apply, Pi.one_apply, op_apply, ← mulVec_mulVec]
    rw [mulVec, dotProduct, sum_filter]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [mulVec_diagonal]
    simp [chainSum, ite_mul, add_assoc]
  rw [he]
  have hd : HasFDerivAt (fun u => u + (B + fun _ => τ)) (ContinuousLinearMap.id ℝ (V n)) A :=
    (hasFDerivAt_id A).add_const _
  exact (T.hasFDerivAt.comp A hd).const_add _

theorem recovered_deriv (hR : ∀ i, potential A B h τ i ≠ 0) :
    HasFDerivAt (fun u => recovered u B h τ)
      ((op (-diagonal fun i => (potential A B h τ i ^ 2)⁻¹)).comp
        (op (chainSum (n+1) * diagonal h))) A :=
  (inverse_deriv (r := potential A B h τ) hR).comp (f := fun u => potential u B h τ) A (potential_deriv A B h τ)

theorem edge_deriv (hr : ∀ i, 0 < r i) (hh : ∀ i, 0 < h i) :
    HasFDerivAt (fun v => recoverEdges v r)
      (op (-diagonal fun i => (h i ^ 2 * prev r i * r i)⁻¹)) h := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hp := prev_pos hr i
  have hx := hr i
  have hz := hh i
  have hx' := hx.ne'
  have hz' := hz.ne'
  have hp' := hp.ne'
  have hu := ((hasFDerivAt_apply (𝕜 := ℝ) i h).mul_const (prev r i)).mul_const (r i)
  have hv := (hasDerivAt_inv (mul_pos (mul_pos hz hp) hx).ne').comp_hasFDerivAt h hu
  convert hv using 1
  ext z
  simp [mulVec_diagonal]
  field_simp

/-- Solve for a at fixed b, c, d. -/
def solveA (r b c : V n) (d : ℝ) : V n :=
  fun i => ((Pi.single 0 (c 0) : V n) i - (Q 0 b c d *ᵥ r) i) / r i

theorem load_split (a b c r : V n) (d : ℝ) :
    Q a b c d *ᵥ r = Q 0 b c d *ᵥ r + a * r := by
  rw [Q_load, Q_load, zero_add, add_assoc a, add_mul, add_comm (a * r)]
  ac_rfl

theorem solveA_eq (hr : ∀ i, r i ≠ 0) (hs : Q a b c d *ᵥ r = Pi.single 0 (c 0)) :
    solveA r b c d = a := by
  rw [load_split] at hs
  funext i
  rw [solveA, ← hs, Pi.add_apply, Pi.mul_apply, add_sub_cancel_left, mul_div_cancel_right₀ _ (hr i)]

theorem solveA_deriv (hr : ∀ i, r i ≠ 0) (hs : Q a b c d *ᵥ r = Pi.single 0 (c 0)) :
    HasFDerivAt (fun v => solveA v b c d)
      (op (-(diagonal (fun i => (r i)⁻¹) * Q a b c d))) r := by
  apply hasFDerivAt_pi'.mpr
  intro i
  let M := op (Q 0 b c d)
  have hl : HasFDerivAt (fun v => M v i) ((ContinuousLinearMap.proj i).comp M) r :=
    hasFDerivAt_pi'.mp M.hasFDerivAt i
  have hi := (hasDerivAt_inv (hr i)).comp_hasFDerivAt r (hasFDerivAt_apply (𝕜 := ℝ) i r)
  have hx := ((hasFDerivAt_const ((Pi.single 0 (c 0) : V n) i) r).sub hl).mul hi
  simp only [solveA, div_eq_mul_inv]
  convert hx using 1
  ext z
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, op_apply,
    neg_mulVec, Pi.neg_apply, ← mulVec_mulVec, mulVec_diagonal, ContinuousLinearMap.smul_apply,
    smul_eq_mul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, M, Pi.sub_apply, Function.comp_apply]
  rw [load_split a b c z, Pi.add_apply, Pi.mul_apply]
  rw [load_split] at hs
  rw [← hs, Pi.add_apply, Pi.mul_apply]
  have hn := hr i
  field_simp
  ring

theorem gap_div_deriv (r B : V n) :
    HasFDerivAt (fun v => gap v / r)
      (op (diagonal (fun i => (r i)⁻¹) * (chainDiff (n+1))ᵀ)) B := by
  let T := op (diagonal (fun i => (r i)⁻¹) * (chainDiff (n+1))ᵀ)
  have he : (fun v => gap v / r) = T := by
    funext v i
    simp [T, gap, ← mulVec_mulVec, mulVec_diagonal, div_eq_mul_inv, mul_comm]
  rw [he]
  exact T.hasFDerivAt

end LadderBox.Ordered

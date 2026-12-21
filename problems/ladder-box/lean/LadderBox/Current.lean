import LadderBox.Chain
import Mathlib.Order.Fin.Basic

/-!
Global inversion of the chain current coordinates in Section 1. There are
n+1 interior sites numbered 0, ..., n, and the final edge is a separate scalar.
-/
noncomputable section

namespace LadderBox.Ordered
open Matrix Finset
open scoped Matrix

abbrev V (n : ℕ) := Fin (n+1) → ℝ
abbrev P (n : ℕ) := V n × V n × V n × ℝ

variable {n : ℕ}

def prev (r : V n) : V n :=
  Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 (fun i => r i.castSucc)

@[simp] theorem prev_zero (r : V n) : prev r 0 = 1 := by simp [prev]
@[simp] theorem prev_succ (r : V n) (i : Fin n) :
    prev r i.succ = r i.castSucc := by simp [prev]

theorem prev_pos {r : V n} (hr : ∀ i, 0 < r i) (i) : 0 < prev r i := by
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa using hr j.castSucc

theorem diff_zero (r : V n) : (chainDiff (n+1) *ᵥ r) 0 = r 0 := by
  rw [chainDiff, sub_mulVec, one_mulVec]
  simp [mulVec, dotProduct]

theorem diff_succ (r : V n) (i : Fin n) :
    (chainDiff (n+1) *ᵥ r) i.succ = r i.succ - r i.castSucc := by
  rw [chainDiff, sub_mulVec, one_mulVec, Pi.sub_apply, mulVec, dotProduct,
    sum_eq_single i.castSucc]
  · simp
  · intro k _ hk
    have hne : i.succ.val ≠ k.val + 1 := by
      change i.val + 1 ≠ k.val + 1
      exact fun h => hk (Fin.ext (Nat.add_right_cancel h).symm)
    simp only [of_apply, hne, if_false, zero_mul]
  · simp

theorem diff_prev (r : V n) :
    chainDiff (n+1) *ᵥ r = r - prev r + Pi.single 0 1 := by
  funext i
  cases i using Fin.cases with
  | zero => simp [diff_zero]
  | succ j => simp [diff_succ]

def gap (A : V n) : V n := (chainDiff (n+1))ᵀ *ᵥ A

theorem gap_cast (A : V n) (i : Fin n) :
    gap A i.castSucc = A i.castSucc - A i.succ := by
  rw [gap, chainDiff, transpose_sub, transpose_one, sub_mulVec, one_mulVec,
    Pi.sub_apply, mulVec, dotProduct, sum_eq_single i.succ]
  · simp
  · intro k _ hk
    have hne : k.val ≠ i.castSucc.val + 1 := fun h => hk (Fin.ext h)
    simp only [transpose_apply, of_apply, hne, if_false, zero_mul]
  · simp

theorem gap_last (A : V n) : gap A (Fin.last n) = A (Fin.last n) := by
  rw [gap, chainDiff, transpose_sub, transpose_one, sub_mulVec, one_mulVec,
    Pi.sub_apply, mulVec, dotProduct]
  have hn : ∀ k : Fin (n+1), k.val ≠ (Fin.last n).val + 1 := by
    intro k
    exact k.isLt.ne
  simp only [transpose_apply, of_apply, hn, if_false, zero_mul, sum_const_zero, sub_zero]

theorem gap_pos_iff (A : V n) :
    (∀ i, 0 < gap A i) ↔ StrictAnti A ∧ ∀ i, 0 < A i := by
  constructor
  · intro h
    have ha : StrictAnti A := Fin.strictAnti_iff_succ_lt.mpr fun i =>
      sub_pos.mp ((gap_cast A i) ▸ h i.castSucc)
    have hl : 0 < A (Fin.last n) := (gap_last A) ▸ h (Fin.last n)
    exact ⟨ha, fun i => lt_of_lt_of_le hl (ha.antitone (Fin.le_last i))⟩
  · rintro ⟨ha, hp⟩ i
    cases i using Fin.lastCases with
    | last => rw [gap_last]; exact hp _
    | cast j => rw [gap_cast]; exact sub_pos.mpr (Fin.strictAnti_iff_succ_lt.mp ha j)

theorem gap_single (t : ℝ) : gap (Pi.single 0 t : V n) = Pi.single 0 t := by
  funext i
  rw [gap, mulVec_single]
  by_cases hi : i = 0
  · subst i
    simp [chainDiff]
  · simp [chainDiff, hi]

theorem gap_inv (r a : V n) : gap (chainTail r a) = r * a := by
  have ht : chainTail r a = (chainSum (n+1))ᵀ *ᵥ (r * a) := by
    funext k
    simp [mulVec, dotProduct, chainTail, chainSum, ite_mul, sum_filter]
  rw [ht, gap, mulVec_mulVec, ← transpose_mul,
    Matrix.mul_eq_one_comm.mp (chainDiff_mul_sum _), transpose_one, one_mulVec]

theorem gap_injective : Function.Injective (gap (n := n)) := by
  intro a b h
  have he := congrArg (fun x => (chainSum (n+1))ᵀ *ᵥ x) h
  simp only [gap, mulVec_mulVec, ← transpose_mul, chainDiff_mul_sum,
    transpose_one, one_mulVec] at he
  exact he

/-- Original tridiagonal Schwinger matrix in incidence form. The final edge
is kept separate since it contributes only to the bottom diagonal entry. -/
def Q (a b c : V n) (d : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  (chainDiff (n+1))ᵀ * diagonal c * chainDiff (n+1) +
    diagonal (a + b + Pi.single (Fin.last n) d)

theorem Q_sym (a b c : V n) (d : ℝ) : (Q a b c d)ᵀ = Q a b c d := by
  simp [Q, transpose_mul, Matrix.mul_assoc]

theorem Q_above (a b c : V n) (d : ℝ) {i j : Fin (n+1)} (hij : i < j) :
    Q a b c d i j = if j.val = i.val + 1 then -c j else 0 := by
  rw [Q, add_apply, diagonal_apply_ne _ hij.ne, add_zero, Matrix.mul_apply, sum_eq_single j]
  · rw [mul_diagonal, transpose_apply]
    simp [chainDiff, (ne_of_lt hij).symm, ite_mul]
    split <;> simp
  · intro k _ hne
    rw [mul_diagonal, transpose_apply]
    by_cases hk : k.val = j.val + 1
    · have hki : k ≠ i := by omega
      have hk' : k.val ≠ i.val + 1 := by omega
      simp [chainDiff, hki, hk']
    · simp [chainDiff, hne, hk]
  · simp

theorem Q_load (a b c r : V n) (d : ℝ) :
    Q a b c d *ᵥ r = gap (c * (r - prev r)) + Pi.single 0 (c 0) +
      (a + b + Pi.single (Fin.last n) d) * r := by
  have dm (v w : V n) : diagonal v *ᵥ w = v * w := by
    funext i
    exact mulVec_diagonal _ _ _
  rw [Q, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, diff_prev, mulVec_add,
    diagonal_mulVec_single, mul_one, mulVec_add, dm, dm]
  change gap _ + gap (Pi.single 0 (c 0)) + _ = _
  rw [gap_single]

theorem Q_rows (a b c : V n) (d : ℝ) :
    Q a b c d *ᵥ (fun _ => 1) = Pi.single 0 (c 0) + (a + b + Pi.single (Fin.last n) d) := by
  have hp : prev (1 : V n) = 1 := by
    funext i
    cases i using Fin.cases <;> simp
  change Q a b c d *ᵥ (1 : V n) = _
  rw [Q_load, hp, sub_self, mul_zero, mul_one, gap, mulVec_zero, zero_add]

variable {a b c : V n} {d : ℝ}

theorem Q_off (hc : ∀ i, 0 < c i) (i j) (hij : i ≠ j) : Q a b c d i j ≤ 0 := by
  have up (s t) (hst : s < t) : Q a b c d s t ≤ 0 := by
    rw [Q_above a b c d hst]
    split
    · exact neg_nonpos.mpr (hc t).le
    · exact le_rfl
  rcases lt_or_gt_of_ne hij with h | h
  · exact up _ _ h
  · rw [← Q_sym, transpose_apply]
    exact up _ _ h

theorem Q_rows_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : 0 < d) (i) : 0 < ∑ j, Q a b c d i j := by
  have he := congrFun (Q_rows a b c d) i
  simp only [mulVec, dotProduct, mul_one, Pi.add_apply, Pi.single_apply] at he
  rw [he]
  apply add_pos_of_nonneg_of_pos
  · split
    · exact (hc 0).le
    · exact le_rfl
  apply add_pos_of_pos_of_nonneg (add_pos (ha i) (hb i))
  split
  · exact hd.le
  · exact le_rfl

/-- The first change of variables. -/
def voltage (a b c : V n) (d : ℝ) : V n := (Q a b c d)⁻¹ *ᵥ Pi.single 0 (c 0)

def resistance (c r : V n) : V n := fun i => (c i * prev r i * r i)⁻¹

theorem voltage_spec (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : 0 < d) :
    Q a b c d *ᵥ voltage a b c d = Pi.single 0 (c 0) := by
  have hu := chain_isUnit (Q_off hc) (Q_rows_pos ha hb hc hd)
  rw [voltage, mulVec_mulVec, mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu),
    one_mulVec]

theorem voltage_unique {r : V n} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : 0 < d) (hs : Q a b c d *ᵥ r = Pi.single 0 (c 0)) :
    voltage a b c d = r := by
  have hu := chain_isUnit (Q_off hc) (Q_rows_pos ha hb hc hd)
  exact Matrix.mulVec_injective_iff_isUnit.mpr hu ((voltage_spec ha hb hc hd).trans hs.symm)

theorem voltage_pos (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : 0 < d) (i) : 0 < voltage a b c d i := by
  apply chain_positive (Q_off hc) (Q_rows_pos ha hb hc hd) _ (hc 0)
    (voltage_spec ha hb hc hd) i
  intro j
  rw [← Q_sym, transpose_apply, Q_above a b c d (show j.castSucc < j.succ from
    Nat.lt_succ_self j.val), if_pos (show j.succ.val = j.castSucc.val + 1 from rfl)]
  exact neg_neg_of_pos (hc j.succ)

theorem resistance_pos {r : V n} (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 < r i) (i) :
    0 < resistance c r i := inv_pos.mpr (mul_pos (mul_pos (hc i) (prev_pos hr i)) (hr i))

theorem factor_voltage {r : V n} (hs : Q a b c d *ᵥ r = Pi.single 0 (c 0)) :
    diagonal r * Q a b c d * diagonal r = chainLaplacian (resistance c r) := by
  apply chain_factorization (Q_sym _ _ _ _) (fun _ _ => Q_above _ _ _ _) hs
  · simp [resistance]
  · intro i j hij
    have hp : prev r j = r i := by
      cases j using Fin.cases with
      | zero => simp at hij
      | succ k =>
        have he : k.castSucc = i := Fin.ext (Nat.add_right_cancel hij)
        rw [prev_succ, he]
    simp [resistance, hp]

end LadderBox.Ordered

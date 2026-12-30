module

public import MirrorPeriods.Moments.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A zero between each pair of consecutive poles
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {p : ℕ → ℝ} {q z w : ℝ} {i j k n : ℕ}

theorem Gap.ne (hg : Gap q z j) (i : ℕ) : z ≠ q^i :=
  (le_or_gt i j).elim
    (fun h => (hg.hi.trans_le (pow_le_pow_of_le_one hg.grid.pos.le hg.grid.lt.le h)).ne)
    (fun h => ((pow_le_pow_of_le_one hg.grid.pos.le hg.grid.lt.le h).trans_lt hg.lo).ne')

theorem Gap.separate (hu : Gap q z j) (hv : Gap q w k) (h : j < k) :
    w < z :=
  hv.hi.trans ((pow_le_pow_of_le_one hu.grid.pos.le hu.grid.lt.le h).trans_lt hu.lo)

/-- Clear the two denominators that vanish at the ends of the interval. -/
def cleared (q : ℝ) (j i : ℕ) (z : ℝ) :=
  if i = j then z - q^(j+1)
  else if i = j+1 then z - q^j
  else (z - q^j)*(z - q^(j+1))/(z - q^i)

theorem cleared_cont (hq : Inside q) (j i : ℕ) :
    ContinuousOn (cleared q j i) (Set.Icc (q^(j+1)) (q^j)) := by
  have hc : ∀ k : ℕ, ContinuousOn (fun z : ℝ => z - q^k) (Set.Icc (q^(j+1)) (q^j)) :=
    fun _ => continuousOn_id.sub continuousOn_const
  unfold cleared
  by_cases h : i = j
  · simpa only [ite_eq_left h] using hc (j+1)
  by_cases hk : i = j+1
  · simpa only [ite_eq_right h, ite_eq_left hk] using hc j
  simp only [ite_eq_right h, ite_eq_right hk]
  refine ((hc j).mul (hc (j+1))).div (hc i) fun z hz => sub_ne_zero.mpr ?_
  exact (lt_or_gt_of_ne h).elim
    (fun hi => (hz.2.trans_lt (pow_right_strictAnti₀ hq.pos hq.lt hi)).ne)
    (fun _ => ((pow_right_strictAnti₀ hq.pos hq.lt (show j+1 < i by omega)).trans_le hz.1).ne')

theorem cleared_eq (hg : Gap q z j) (i : ℕ) :
    cleared q j i z * z = kernel q z i * ((z - q^j)*(z - q^(j+1))) := by
  by_cases h : i = j
  · rw [cleared, ite_eq_left h, h, kernel, ← mul_assoc,
      div_mul_cancel₀ _ (sub_ne_zero.mpr (hg.ne _)), mul_comm]
  by_cases h' : i = j+1
  · rw [cleared, ite_eq_right h, ite_eq_left h', h', kernel, mul_comm (z-q^j) (z-q^(j+1)),
      ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (hg.ne _)), mul_comm]
  rw [cleared, ite_eq_right h, ite_eq_right h', kernel, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]

def eqn (p : ℕ → ℝ) (n : ℕ) (q : ℝ) (j : ℕ) (z : ℝ) :=
  ∑ i ∈ range (n+1), p i * cleared q j i z

theorem eqn_cont (hq : Inside q) (p : ℕ → ℝ) (n j : ℕ) :
    ContinuousOn (eqn p n q j) (Set.Icc (q^(j+1)) (q^j)) :=
  continuousOn_finsetSum (range (n+1)) fun i _ =>
    continuousOn_const.mul (cleared_cont hq j i)

theorem endpoints (hp : Ratios p) (hq : Inside q) (hj : j < n) :
    eqn p n q j (q^(j+1)) < 0 ∧ 0 < eqn p n q j (q^j) := by
  have hq' := pow_right_strictAnti₀ hq.pos hq.lt (Nat.lt_succ_self j)
  constructor
  · rw [eqn, sum_eq_single_of_mem (j+1) (mem_range.mpr (Nat.succ_lt_succ hj))]
    · simpa [cleared] using mul_neg_of_pos_of_neg (hp.pos (j+1)) (sub_neg.mpr hq')
    exact fun b _ hb => by simp [cleared, hb]
  rw [eqn, sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_lt hj))]
  · simpa [cleared] using mul_pos (hp.pos j) (sub_pos.mpr hq')
  exact fun b _ hb => by simp [cleared, hb]

theorem zero_kernel (hg : Gap q z j) (he : eqn p n q j z = 0) :
    dot p n (kernel q z) 1 = 0 := by
  refine (mul_eq_zero.mp (show _ * ((z - q^j)*(z - q^(j+1))) = 0 from ?_)).resolve_right
    (mul_ne_zero (sub_ne_zero.mpr hg.hi.ne) (sub_ne_zero.mpr hg.lo.ne'))
  simpa only [dot, eqn, sum_mul, Pi.one_apply, mul_one, mul_assoc, cleared_eq hg, zero_mul]
    using congrArg (· * z) he

structure Poles (p : ℕ → ℝ) (n : ℕ) (q : ℝ) (u : ℕ → ℝ) : Prop where
  gap : ∀ j < n, Gap q (u j) j
  zero : ∀ j < n, dot p n (kernel q (u j)) 1 = 0

theorem poles_exist (hp : Ratios p) (hq : Inside q) (n : ℕ) :
    ∃ u, Poles p n q u := by
  have h : ∀ j, ∃ z, j < n → Gap q z j ∧ dot p n (kernel q z) 1 = 0 := by
    intro j
    by_cases hj : j < n
    · obtain ⟨z, hz, he⟩ := intermediate_value_Ioo
        (pow_le_pow_of_le_one hq.pos.le hq.lt.le (Nat.le_succ j))
        (eqn_cont hq p n j) (show 0 ∈ Set.Ioo _ _ from endpoints hp hq hj)
      exact ⟨z, fun _ => ⟨⟨hq, hz.1, hz.2⟩, zero_kernel ⟨hq, hz.1, hz.2⟩ he⟩⟩
    exact ⟨0, fun hn => (hj hn).elim⟩
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice h
  exact ⟨u, fun j hj => (hu j hj).1, fun j hj => (hu j hj).2⟩

end MirrorPeriods.Moments

module

public import MirrorPeriods.Moments.Poles
public import MirrorPeriods.Moments.Dual

/-!
# Partial fractions and the expansion of the height function
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {p u : ℕ → ℝ} {q z w : ℝ} {j k n : ℕ}

theorem dot_pos (hp : Ratios p) {f : ℕ → ℝ} (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    0 < dot p n f f :=
  sum_pos (fun i _ => (mul_pos (hp.pos i) (mul_self_pos.mpr (hf i))).trans_eq
    (mul_assoc _ _ _).symm) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))

theorem dot_flip (p : ℕ → ℝ) (n : ℕ) (f g : ℕ → ℝ) : dot p n f g = dot p n g f :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem dot_kernel (hz : Gap q z j) (hw : Gap q w k) (hzw : z ≠ w)
    (ez : dot p n (kernel q z) 1 = 0) (ew : dot p n (kernel q w) 1 = 0) :
    dot p n (kernel q z) (kernel q w) = 0 := by
  have h : (z-w)*dot p n (kernel q z) (kernel q w) =
      z*dot p n (kernel q w) 1 - w*dot p n (kernel q z) 1 := by
    simp only [dot, Pi.one_apply, mul_one, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold kernel
    field_simp [sub_ne_zero.mpr (hz.ne i), sub_ne_zero.mpr (hw.ne i)]
    ring
  simpa only [ez, ew, mul_zero, sub_zero, mul_eq_zero, sub_ne_zero.mpr hzw, false_or] using h

def modes (q : ℝ) (u : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => 1
  | j+1 => kernel q (u j)

theorem Poles.orthogonal (hp : Ratios p) (hu : Poles p n q u) :
    Orthogonal p n (modes q u) := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    rintro (_ | i) hi (_ | j) hj hij
    case succ.succ =>
      exact dot_kernel (hu.gap i hi) (hu.gap j hj)
        ((lt_or_gt_of_ne (fun (e : i = j) => hij (congrArg Nat.succ e))).elim
          (fun h => ((hu.gap i hi).separate (hu.gap j hj) h).ne')
          (fun h => ((hu.gap j hj).separate (hu.gap i hi) h).ne))
        (hu.zero i hi) (hu.zero j hj)
    · exact (hij rfl).elim
    · exact (dot_flip _ _ _ _).trans (hu.zero j hj)
    exact hu.zero i hi
  rintro (_ | i) hi
  · exact dot_pos hp (fun _ => one_ne_zero) n
  exact dot_pos hp (fun j => div_ne_zero (hu.gap i hi).pos.ne'
    (sub_ne_zero.mpr ((hu.gap i hi).ne j))) n

theorem Poles.expand (hp : Ratios p) (hu : Poles p n q u) {i : ℕ} (hi : i ≤ n) :
    (i:ℝ) = slope p n 1 +
      ∑ j ∈ range n, kernel q (u j) i * slope p n (kernel q (u j)) := by
  simpa only [sum_range_succ', modes, Pi.one_apply, one_mul, height, add_comm (slope p n 1)]
    using (hu.orthogonal hp).expand hi

end MirrorPeriods.Moments

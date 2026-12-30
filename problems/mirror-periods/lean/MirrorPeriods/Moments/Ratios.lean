module

public import MirrorPeriods.Moments.Kernels

/-!
# Log-concavity of sequences and tilting by a geometric weight
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def ratio (p : ℕ → ℝ) (n : ℕ) := p (n+1) / p n

structure Ratios (p : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < p i
  anti : Antitone (ratio p)

def tilt (p : ℕ → ℝ) (x : ℝ) (n : ℕ) := p n / x^n

variable {p : ℕ → ℝ} {x : ℝ} {i j k : ℕ}

theorem ratio_tilt (p : ℕ → ℝ) (x : ℝ) (i : ℕ) (hx : 0 < x) :
    ratio (tilt p x) i = ratio p i / x := by
  rw [ratio, tilt, tilt, ratio, div_div_div_comm, pow_succ,
    mul_div_cancel_left₀ _ (pow_pos hx i).ne']

theorem Ratios.tilted (hp : Ratios p) (hx : 0 < x) : Ratios (tilt p x) :=
  ⟨fun i => div_pos (hp.pos i) (pow_pos hx i),
    fun {_ _} hab => (ratio_tilt _ _ _ hx).trans_le
      ((div_le_div_of_nonneg_right (hp.anti hab) hx.le).trans_eq (ratio_tilt _ _ _ hx).symm)⟩

theorem of_tilted (hp : Ratios (tilt p x)) (hx : 0 < x) : Ratios p := by
  refine ⟨fun i => ?_, fun {a b} hab => ?_⟩
  · simpa only [tilt, div_mul_cancel₀ _ (pow_pos hx i).ne'] using mul_pos (hp.pos i) (pow_pos hx i)
  simpa only [ratio_tilt _ _ _ hx, div_le_div_iff_of_pos_right hx] using hp.anti hab

theorem Ratios.between (hp : Ratios p) (hij : i ≤ j) (hjk : j ≤ k) :
    min (p i) (p k) ≤ p j := by
  rcases le_total 1 (ratio p j) with h | h
  · have hm : MonotoneOn p (Set.Iic j) := monotoneOn_of_le_succ Set.ordConnected_Iic
      fun a _ ha _ => (one_le_div (hp.pos a)).mp (h.trans (hp.anti ha))
    exact min_le_of_left_le (hm hij Set.self_mem_Iic hij)
  have hm : AntitoneOn p (Set.Ici j) := antitoneOn_of_succ_le Set.ordConnected_Ici
    fun a _ ha _ => (div_le_one (hp.pos a)).mp ((hp.anti ha).trans h)
  exact min_le_of_right_le (hm Set.self_mem_Ici hjk hjk)

def right (p : ℕ → ℝ) (x : ℝ) (j a : ℕ) := tilt p x (j+1+a) * x^(j+1)
def left (p : ℕ → ℝ) (x : ℝ) (j a : ℕ) := tilt p x (j-a) * x^(j+1)

theorem Ratios.right (hp : Ratios p) (hx : 0 < x) (j a : ℕ) :
    0 < Moments.right p x j a :=
  mul_pos ((hp.tilted hx).pos _) (pow_pos hx _)

theorem Ratios.left (hp : Ratios p) (hx : 0 < x) (j a : ℕ) :
    0 < Moments.left p x j a :=
  mul_pos ((hp.tilted hx).pos _) (pow_pos hx _)

theorem span_right (hp : Ratios p) (hx : 0 < x) (j R L : ℕ) :
    Span R L (right p x j) (left p x j) := by
  intro i _ a _ b hba
  rw [min_comm, right, left, left, ← min_mul_of_nonneg _ _ (pow_pos hx _).le]
  exact mul_le_mul_of_nonneg_right
    ((hp.tilted hx).between (Nat.sub_le_sub_left hba _) (by omega)) (pow_pos hx _).le

theorem span_left (hp : Ratios p) (hx : 0 < x) (j R L : ℕ) :
    Span L R (left p x j) (right p x j) := by
  intro i _ a _ b hba
  rw [left, right, right, ← min_mul_of_nonneg _ _ (pow_pos hx _).le]
  exact mul_le_mul_of_nonneg_right
    ((hp.tilted hx).between (by omega) (Nat.add_le_add_left hba _)) (pow_pos hx _).le

end MirrorPeriods.Moments

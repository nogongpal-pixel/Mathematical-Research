import SwitchCount
import SwitchDrift
import AzumaCover

/-! Use a fixed common denominator for all partial sums by setting
increments to zero beyond the time being tested. This also treats
a stopped path as a sequence with nulls appended. -/
namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensAzuma QueensGrowth

def freeze {α : Type} (i : Nat) (δ : Nat → List α → Int) (j : Nat) :=
  if j < i then δ j else fun _ => 0

private theorem prediction_zero {α : Type} [DecidableEq α] (ps : List (List α))
    (w : List α → Nat) (i D : Nat) (p : List α) :
    prediction ps w i D (fun _ => 0) p = 0 := by
  have z (qs : List (List α)) : isum qs (fun _ => 0) = 0 := by
    induction qs with
    | nil => rfl
    | cons q qs ih => exact (show (0:Int) + isum qs (fun _ => 0) = 0 by rw [ih]; rfl)
  simp only [prediction,numerator,Int.mul_zero,z,Int.zero_mul]

theorem freeze_compensated {α : Type} [DecidableEq α] (ps : List (List α))
    (w : List α → Nat) (n : Nat) (δ : Nat → List α → Int) (i j : Nat) (p : List α) :
    compensated ps w n (freeze i δ) j p = compensated ps w n δ (min j i) p := by
  induction j with
  | zero => simp [compensated]
  | succ j ih =>
    rw [compensated,ih]
    by_cases lt : j < i
    · rw [Nat.min_eq_left lt,Nat.min_eq_left (Nat.le_of_lt lt),freeze,if_pos lt,compensated]
    rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),freeze,if_neg lt,
      prediction_zero,Int.mul_zero,Int.sub_zero,Int.add_zero]

variable {k i : Nat} {c : Int} {a : Cell} {ps : List (List Cell)} {w : List Cell → Nat}

structure Plan (k : Nat) where
  C : Nat
  early : Nat
  gain : Nat
  L : Nat
  T : Nat
  s : Nat
  kp : 0 < k
  large : C ≤ k
  base : 2*18 < L
  budget : 2*s*((2*18)*(2*18)) ≤ L*L
  time : steps k ≤ s*(8*width k)
  size : 2*(8*width k)*L ≤ T
  target : k^(steps k+1)*(18*loss k + 2*T) ≤ gain * min (steps k) early * (k-C)^steps k

noncomputable def observe (k : Nat) (c : Int) (plan : Plan k) (a : Cell) (i : Nat) :
    Observation Cell :=
  ⟨steps k,18,plan.L,plan.T,plan.s,freeze i (delta k c a)⟩

theorem observe_valid (par : c=0 ∨ c=1) (pack : ∀ p ∈ ps, Pack k c p)
    (plan : Plan k) (a : Cell) (i : Nat) :
    Observation.Valid ps (8*width k) (observe k c plan a i) := by
  refine ⟨?_,?_,plan.base,plan.budget,plan.time,plan.size⟩
  · intro j _ p _ q _ eq
    have prev := (QueensChain.next_prefix j p q).mp eq
    change freeze i (delta k c a) j p = freeze i (delta k c a) j q
    unfold freeze
    split
    · simp only [delta,count,eq,prev.1]
    rfl
  · intro j _ p hp
    change (freeze i (delta k c a) j p).natAbs ≤ 18
    unfold freeze
    split
    · exact switch_jump par (pack p hp) a j
    exact Nat.zero_le _

/-- It suffices to verify this drift only along completed prefixes with
the two indices still free. The compensation uses the entire law. -/
def Drift (ps : List (List Cell)) (w : List Cell → Nat) (k : Nat) (c : Int)
    (plan : Plan k) : Prop :=
  let D := denominator ps w (steps k)
  ∀ p ∈ ps, p.length = steps k → ∀ a ∈ grid k, a.1 ≠ a.2 → Free p a.1 → Free p a.2 →
    ∀ i < steps k, ((D * reward plan.early plan.gain i : Nat):Int) ≤
      (k:Int) * prediction ps w i D (delta k c a i) p +
      (plan.C:Int) * ((D * count k c a i p : Nat):Int)

theorem rich_of_quiet (plan : Plan k) (pos : ∀ p ∈ ps, 0 < w p)
    (drift : Drift ps w k c plan) {p : List Cell} (hp : p ∈ ps)
    (pack : Pack k c p) (len : p.length = steps k)
    (quiet : ∀ a ∈ grid k, ∀ i ≤ steps k, ¬ Observation.hit ps w (observe k c plan a i) p) :
    Rich k c p := by
  intro x y hx hy ne fx fy
  let b : Cell := (x,y)
  have hb : b ∈ grid k := mem_grid.mpr
    ⟨QueensOrient.mem_indices.mpr hx,QueensOrient.mem_indices.mpr hy⟩
  refine ⟨_,switch_candidates pack b,?_⟩
  let D := denominator ps w (steps k)
  let Z := fun j => compensated ps w (steps k) (delta k c b) j p
  have small (i : Nat) (hi : i ≤ steps k) : (Z i).natAbs ≤ D * plan.T := by
    have h := quiet b hb i hi
    simp only [Observation.hit,observe,excursion,freeze_compensated,Nat.min_eq_right hi,
      decide_eq_true_eq] at h
    exact Nat.le_of_lt (Nat.lt_of_not_le h)
  have bound := drift_bound (A := fun j => count k c b j p) plan.large plan.kp
    (denominator_pos pos (steps k)) (drift p hp len b hb ne fx fy)
    (fun i _ => compensated_step ps w (steps k) (delta k c b) i p) small plan.target
  dsimp only [count] at bound
  rw [List.take_of_length_le (Nat.le_of_eq len)] at bound
  rw [len,show k - steps k = loss k by have := step_sum k; omega]
  exact bound

#print axioms rich_of_quiet
end QueensSwitch

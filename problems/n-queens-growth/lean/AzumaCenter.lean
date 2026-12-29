import AzumaUnion
import AzumaFibres

/-! Conditional centering of a raw process on the observed prefix
filtration. The denominator is common to every path and every step,
so rescaling jump and threshold by it leaves the tail bound unchanged. -/

namespace QueensAzuma
open QueensChain QueensGrowth
variable {α : Type} {ps : List (List α)} {w : List α → Nat}
variable {δ : Nat → List α → Int} {i n B L T s h : Nat}

def Adapted (ps : List (List α)) (n : Nat) (δ : Nat → List α → Int) : Prop :=
  ∀ i < n, ∀ p ∈ ps, ∀ q ∈ ps, p.take (i+1) = q.take (i+1) → δ i p = δ i q

variable [DecidableEq α]

def compensated (ps : List (List α)) (w : List α → Nat) (n : Nat)
    (δ : Nat → List α → Int) : Nat → List α → Int
  | 0, _ => 0
  | i+1, p =>
    let D := denominator ps w n
    compensated ps w n δ i p + ((D:Int) * δ i p - prediction ps w i D (δ i) p)

theorem compensated_step (ps : List (List α)) (w : List α → Nat) (n : Nat)
    (δ : Nat → List α → Int) (i : Nat) (p : List α) :
    compensated ps w n δ (i+1) p - compensated ps w n δ i p =
    (denominator ps w n : Int) * δ i p - prediction ps w i (denominator ps w n) (δ i) p := by
  rw [compensated]
  omega

theorem compensated_prior (ad : Adapted ps n δ) (hi : i ≤ n)
    {p q : List α} (hp : p ∈ ps) (hq : q ∈ ps) (eq : p.take i = q.take i) :
    compensated ps w n δ i p = compensated ps w n δ i q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have earlier := (next_prefix i p q).mp eq
    rw [compensated,compensated,ih (by omega) earlier.1,ad i hi p hp q hq eq,
      same_prediction earlier.1]

theorem centered_of_adapted (w : List α → Nat) (ad : Adapted ps n δ)
    (jump : ∀ i < n, ∀ p ∈ ps, (δ i p).natAbs ≤ B) :
    Centered ps w (compensated ps w n δ) n (denominator ps w n * (2*B)) := by
  constructor
  · exact fun _ _ => rfl
  · intro i hi p hp
    have pred := prediction_bound (fun _ hq => prefix_dvd w hi hq) (jump i hi) hp
    have obs : ((denominator ps w n : Int) * δ i p).natAbs ≤ denominator ps w n * B := by
      rw [Int.natAbs_mul,Int.natAbs_ofNat]
      exact Nat.mul_le_mul_left _ (jump i hi p hp)
    rw [compensated_step,Nat.mul_left_comm _ 2]
    omega
  · intro i hi f
    simp only [compensated_step]
    exact predictive_test (fun _ hq => prefix_dvd w hi hq) (δ i)
      (fun p => f (compensated ps w n δ i p))
      (fun _ hp _ hq e => congrArg f (compensated_prior ad (Nat.le_of_lt hi) hp hq e))

theorem tail_of_adapted (pos : ∀ p ∈ ps, 0 < w p) (ad : Adapted ps n δ)
    (jump : ∀ i < n, ∀ p ∈ ps, (δ i p).natAbs ≤ B)
    (hb : 2*B < L) (budget : 2*s*((2*B)*(2*B)) ≤ L*L)
    (time : n ≤ s*h) (size : 2*h*L ≤ T) :
    massIf ps w (excursion (compensated ps w n δ) n (denominator ps w n * T)) * 2^h ≤
    2 * total ps w := by
  let D := denominator ps w n
  have hd : 0 < D := denominator_pos pos n
  refine (centered_of_adapted w ad jump).azuma (L := D*L) (s := s)
    (Nat.mul_lt_mul_of_pos_left hb hd) ?_ time ?_ (Nat.le_refl _)
  · calc
      _ = (D*D) * (2*s*((2*B)*(2*B))) := by unfold D; ac_rfl
      _ ≤ (D*D) * (L*L) := Nat.mul_le_mul_left _ budget
      _ = _ := by ac_rfl
  · rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ size

#print axioms centered_of_adapted
#print axioms tail_of_adapted
end QueensAzuma

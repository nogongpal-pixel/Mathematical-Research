import SurvivalTotal

/-! # Local tracking data on stopped paths

A signal is a signed integer observable of the prefix. The scale can
be any common denominator. The additive offset in the error absorbs
the second-order drift even at a state of zero discrepancy.
-/
namespace QueensTrack
open QueensGeometry QueensAzuma QueensGrowth QueensSwitch

abbrev Path := List Cell
abbrev Signal := Path → Int

def peak {α : Type} (xs : List α) (g : α → Nat) :=
  (xs.map g).foldr Nat.max 0

theorem peak_le {α : Type} {xs : List α} {g : α → Nat} {a : Nat}
    (h : ∀ x ∈ xs, g x ≤ a) : peak xs g ≤ a := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self),ih fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem le_peak {α : Type} {xs : List α} {x : α} (g : α → Nat) (hx : x ∈ xs) :
    g x ≤ peak xs g := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih hx) (Nat.le_max_right _ _)

def jump (g : Signal) (i : Nat) (p : Path) := g (p.take (i+1)) - g (p.take i)

structure Monitor (k : Nat) where
  signals : List Signal
  C : Nat
  offset : Nat
  initial : Nat
  B : Nat
  L : Nat
  T : Nat
  s : Nat
  few : signals.length ≤ (2*k+1)^3
  base : 2*B < L
  budget : 2*s*((2*B)*(2*B)) ≤ L*L
  time : steps k ≤ s*(8*width k)
  size : 2*(8*width k)*L ≤ T
  start : ∀ g ∈ signals, (g []).natAbs ≤ initial

variable {k : Nat} (m : Monitor k) (ps : List Path) (w : Path → Nat)

def error (p : Path) := m.offset + peak m.signals (fun g => (g p).natAbs)
def debit (p : Path) (i : Nat) :=
  peak m.signals (fun g => (prediction ps w i (denominator ps w (steps k)) (jump g i) p).natAbs)

def ceiling := (m.offset+m.initial+m.T)*(2*width k^2)^m.C

/-- Local bounds on the change and the conditional mean of each observable.
The last field concerns why an incomplete path terminated. -/
structure Controlled : Prop where
  bounded : ∀ g ∈ m.signals, ∀ p ∈ ps, ∀ i < p.length, (jump g i p).natAbs ≤ m.B
  drift : ∀ p ∈ ps, ∀ i < p.length,
    debit m ps w p i * (k-i) ≤ m.C * (denominator ps w (steps k) * error m (p.take i))
  exit : ∀ p ∈ ps, p.length < steps k → ceiling m < error m p

def test (g : Signal) (i : Nat) : Observation Cell :=
  ⟨steps k, m.B, m.L, m.T, m.s, freeze i (jump g)⟩

def tests :=
  m.signals.flatMap fun g => (List.range (steps k+1)).map (test m g)

theorem test_valid (h : Controlled m ps w) {g : Signal} (hg : g ∈ m.signals) (u : Nat) :
    Observation.Valid ps (8*width k) (test m g u) := by
  refine ⟨?_,?_,m.base,m.budget,m.time,m.size⟩
  · intro i _ p _ q _ e
    have earlier := (QueensChain.next_prefix i p q).mp e
    change freeze u (jump g) i p = freeze u (jump g) i q
    unfold freeze; split <;> simp only [jump,e,earlier.1]
  · intro i _ p hp
    change (freeze u (jump g) i p).natAbs ≤ m.B
    unfold freeze
    split
    · by_cases lt : i < p.length
      · exact h.bounded g hg p hp i lt
      simp [jump,List.take_of_length_le (show p.length ≤ i by omega),
        List.take_of_length_le (show p.length ≤ i+1 by omega)]
    exact Nat.zero_le _

theorem test_size : (tests m).length ≤ (2*k+1)^4 := by
  rw [tests, QueensPerm.flat_length _ (n := steps k+1) (by
    intro _ _; rw [List.length_map,List.length_range]),Nat.pow_succ _ 3]
  rw [Nat.mul_comm (steps k+1)]
  exact Nat.mul_le_mul m.few (by unfold steps; omega)

end QueensTrack

import Balanced
import LocalTracking
import GridLower

/-!
# A deterministic test on single moves

The input concerns only an oriented matching p and its one-edge
extensions. All quantities are integer valued. Neither a probability
law nor the number of successful histories occurs in the test.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensCompletion QueensGrowth QueensWalk QueensSwitch
open QueensTrack (Signal Path Monitor peak)
variable {k H d C B : Nat} {c : Int} {f : Density k} {plan : Plan k}
  {xs : List Signal} {mon : Monitor k} {p : Path}

def discrepancy (B : Nat) (xs : List Signal) (p : Path) :=
  B + peak xs (fun g => (g p).natAbs)

def FieldTest (f : Density k) (c : Int) (d C B : Nat) (xs : List Signal) : Prop :=
  ∀ p : Path, Pack k c p → p.length < steps k → (∀ e ∈ p, e.1 < e.2) →
    discrepancy B xs p * width k ^ d ≤ k*B →
    tracking f c p = false ∧
    floorTerm f p.length * common f c p.length ≤ unit f * Z f c p ∧
    (∀ g ∈ xs, ∀ e ∈ moves k c p, (moveChange g p e).natAbs ≤ B) ∧
    (∀ g ∈ xs, (moveSum (rawRule f c) g p).natAbs * (k-p.length) ≤
      C * (Z f c p * discrepancy B xs p))

theorem nonempty_moves (short : p.length < steps k)
    (low : floorTerm f p.length * common f c p.length ≤ unit f * Z f c p) :
    ∃ e, e ∈ moves k c p := by
  have lt := Nat.lt_of_lt_of_le short (Nat.sub_le k _)
  have pos : 0 < floorTerm f p.length := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by unfold width; omega) (by omega)) f.pos)
    (Nat.pow_pos (by omega))
  have z := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
    (Nat.mul_pos pos (common_pos f c _)) low)
  change 0 < QueensChain.total (moves k c p) (score f c p.length) at z
  cases h : moves k c p with
  | nil => simp [h] at z
  | cons e es => exact ⟨e,List.mem_cons_self⟩

theorem local_of_field (hc : c=0 ∨ c=1) (reg : Regular f c plan H)
    (test : FieldTest f c d C B xs) (sig : mon.signals = xs) (off : mon.offset = B)
    (step : mon.B = B) (loss : mon.C = C)
    (lim : QueensTrack.ceiling mon * width k ^ d ≤ k*B) :
    LocalControl f c plan mon := by
  intro p pack short orient small
  have eq : QueensTrack.error mon p = discrepancy B xs p := by
    rw [QueensTrack.error,off,sig]; rfl
  rw [eq] at small ⊢
  obtain ⟨ok,low,change,drift⟩ := test p pack short orient
    (Nat.le_trans (Nat.mul_le_mul_right _ small) lim)
  rw [sig,step,loss]
  refine ⟨?_,nonempty_moves short low,change,drift⟩
  have clear := (checkLocal_iff k c _ plan p).mpr (local_of_tracking hc reg ok)
  change ((tracking f c p || !checkLocal k c (score f c) plan p) ||
    decide (unit f * Z f c p < floorTerm f p.length * common f c p.length)) = false
  simp [ok,clear,Nat.not_lt.mpr low]

theorem local_lower {u v m : Nat} (hc : c=0 ∨ c=1) (hk : 4 ≤ k) (hw : 8 ≤ width k)
    (size : width k ^ 20 ≤ k) (large : 2^(192*m) ≤ k) (hs : Strict f c)
    (energy : EnergyAt f c m (QueensGrid.priceTarget k c u v m))
    (test : LocalControl f c plan mon) :
    QueensGrid.priceTarget k c u v m ≤ (2^k)^2 * A k c ^ (8*m) := by
  obtain ⟨acc,fail⟩ := estimates_of_local hc hk hw size hs test
  exact QueensGrid.weight_test hc large acc fail energy

#print axioms local_lower
end QueensGreedy

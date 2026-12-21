import LadderBox.FirstThree
import LadderBox.PairDerivative
import LadderBox.SingletonCubic

/-! # The remaining boundary coefficient as a finite sum of real integrals -/
noncomputable section
namespace LadderBox.OrderedGaps
open Finset MeasureTheory
variable {n k p : ℕ} {x : ℝ}

def singleContribution (n k p : ℕ) (x : ℝ) (a : Gap n) :=
  gapRate n k p a * ∫ w, singletonCubic k p x a w ∂ladderMeasure (Option (Fin n)) (Gap n)

/-- Each two-element set is counted once. The symmetric formula avoids choosing
an ordering of the two gaps. -/
def faceContribution (n k p : ℕ) (x : ℝ) (S : Finset (Gap n)) : ℝ :=
  if S.card = 1 then ∑ a ∈ S, singleContribution n k p x a
  else if S.card = 2 then (∑ a ∈ S, ∑ b ∈ S.erase a, pairContribution n k p x a b) / 2
  else 0

def sectorBoundary (n k p : ℕ) (x : ℝ) :=
  ∑ S ∈ surfaces n, faceContribution n k p x S

def meanBoundary (n : ℕ) (x : ℝ) :=
  LadderBox.Sector.average n (fun k p => sectorBoundary n (min k p) (max k p) x)

theorem face_pair {a b : Gap n} (hab : a ≠ b) (k p : ℕ) (x : ℝ) :
    faceContribution n k p x {a,b} = pairContribution n k p x a b := by
  simp [faceContribution, hab, erase_insert_of_ne, pairContribution_swap n k p x b a]

theorem faceThree_integral (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (S : Finset (Gap n)) :
    faceThree n k p x S = -2 * (faceContribution n k p x S : ℂ) := by
  by_cases hs : S.card = 1
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hs
    simp only [faceThree, faceContribution, card_singleton, if_true, sum_singleton,
      singleContribution, weighted_singleton_cubic hkp hpn hx a]
    push_cast
    ring
  by_cases ht : S.card = 2
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp ht
    rw [face_pair hab]
    simp only [faceThree, ht, show (2 : ℕ) ≠ 1 by decide, if_false, if_true]
    exact weighted_pair hkp hpn hx hab
  simp [faceThree, faceContribution, hs, ht]

theorem meanThree_integral (n : ℕ) (hx : 0 < x) :
    meanThree n x = -2 * (meanBoundary n x : ℂ) := by
  simp only [meanThree, meanBoundary, LadderBox.Sector.average, sectorThree, sectorBoundary,
    Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  refine sum_congr rfl fun k hk => sum_congr rfl fun p hp => sum_congr rfl fun S _ => ?_
  rw [faceThree_integral min_le_max
    (max_le (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hp))) hx]
  ring

end LadderBox.OrderedGaps
end

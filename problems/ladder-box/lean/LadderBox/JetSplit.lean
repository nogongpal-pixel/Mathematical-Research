import LadderBox.FaceDerivative
import LadderBox.Piece

/-! # Isolating the two nonconstant boundary coefficients -/
noncomputable section
namespace LadderBox.OrderedGaps
open Finset Filter Asymptotics
open scoped Topology
variable {n k p : ℕ} {x : ℝ}

def faceThree (n k p : ℕ) (x : ℝ) (S : Finset (Gap n)) : ℂ :=
  let f := weightedFace n k p x S
  if S.card = 1 then deriv (deriv f) 0 / 2
  else if S.card = 2 then deriv f 0 else 0

def sectorThree (n k p : ℕ) (x : ℝ) : ℂ :=
  ∑ S ∈ surfaces n, faceThree n k p x S

def meanThree (n : ℕ) (x : ℝ) :=
  ∑ k ∈ range (n + 1), ∑ p ∈ range (n + 1),
    (((n.choose k : ℝ) * n.choose p / 4^n : ℝ) : ℂ) *
      sectorThree n (min k p) (max k p) x

theorem sum_singles (f : Finset (Gap n) → ℂ) :
    (∑ S ∈ surfaces n, if S.card = 1 then f S else 0) = ∑ a : Gap n, f {a} := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun a _ => {a}) (fun _ _ => by simp [surfaces])
    (fun _ _ _ _ h => singleton_inj.mp h) ?_ (fun _ _ => rfl)
  intro S h
  obtain ⟨a, rfl⟩ := card_eq_one.mp (mem_filter.mp h).2
  exact ⟨a, mem_univ _, rfl⟩

theorem sector_split (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x) (q : ℂ) :
    sectorJet n k p x q =
      q^2 * ∑ a : Gap n, deriv (weightedFace n k p x {a}) 0 +
      q^3 * sectorThree n k p x := by
  rw [← sum_singles (fun S => deriv (weightedFace n k p x S) 0), sectorThree, mul_sum,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  by_cases ho : S.card = 1
  · simp only [faceJet, faceThree, ho, if_true,
      deriv_dslope_zero (weighted_analytic hkp hpn hx (surface_nonempty hS))]
  · by_cases ht : S.card = 2 <;> simp [faceJet, faceThree, ho, ht]

open LadderBox.Sector in
theorem mean_split (n : ℕ) (hx : 0 < x) (q : ℂ)
    (f : ℕ → ℕ → ℝ)
    (h : ∀ k p, k ≤ p → p ≤ n →
      (∑ a : Gap n, deriv (weightedFace n k p x {a}) 0) = -2 * (f k p : ℂ)) :
    meanJet n x q =
      q^2 * (-2 * (average n (fun k p => f (min k p) (max k p)) : ℂ)) +
      q^3 * meanThree n x := by
  simp only [meanJet, meanThree, average, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => sum_congr rfl fun p hp => ?_
  have hb := max_le (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hp))
  rw [sector_split min_le_max hb hx, h _ _ min_le_max hb]
  ring

end LadderBox.OrderedGaps
end

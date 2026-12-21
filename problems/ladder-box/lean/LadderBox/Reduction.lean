import LadderBox.LogSectors
import LadderBox.FaceTaylor
import LadderBox.GapLeading

/-! # From single sectors to the Schwinger integral -/
namespace LadderBox.Ordered
noncomputable section
open OrderedGaps MeasureTheory Finset Filter Asymptotics
open scoped Topology

variable {n : ℕ} {x q : ℝ}

/-- Outer factor in the ordered logarithmic coordinates. N denotes loop count. -/
def outside (N : ℕ) (x q : ℝ) : ℝ :=
  Real.exp (-(N : ℝ) * Real.eulerMascheroniConstant * q) * x ^ (-(N : ℝ) * q)

def countMass (N k p : ℕ) : ℝ := (N.choose k : ℝ) * N.choose p / 4 ^ N

def slice (n : ℕ) (x q : ℝ) (c : Counts n) : ℂ :=
  ((outside (n+1) x q * ∫ w in logPiece c, logCore x q w : ℝ) : ℂ)

def expectedSlice (N k p : ℕ) (x q : ℝ) : ℂ :=
  (besselC N : ℂ) * (countMass N k p : ℂ) * fullSector N (min k p) (max k p) x q

theorem countMass_swap (N k p : ℕ) : countMass N k p = countMass N p k := by
  simp only [countMass, mul_comm]

theorem expectedSlice_swap (N k p : ℕ) (x q : ℝ) :
    expectedSlice N k p x q = expectedSlice N p k x q := by
  rw [expectedSlice, expectedSlice, countMass_swap, min_comm, max_comm]

theorem sum_slices (n : ℕ) (x q : ℝ) :
    (∑ c : Counts n, expectedSlice (n+1) c.1 c.2 x q) =
      (besselC (n+1) : ℂ) * fullNormalized (n+1) x q := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_eq_sum_range
    (fun k => ∑ p : Fin (n+2), expectedSlice (n+1) k p x q)]
  simp only [fullNormalized, mul_sum]
  exact sum_congr rfl fun k _ => (Fin.sum_univ_eq_sum_range
    (fun p => expectedSlice (n+1) k p x q) (n+2)).trans
      (sum_congr rfl fun p _ => mul_assoc _ _ _)

theorem box_by_slices (hx : 0 < x) (hq : 0 < q)
    (hint : ∀ c : Counts n, IntegrableOn (logCore x q) (logPiece c))
    (heq : ∀ c : Counts n, slice n x q c = expectedSlice (n+1) c.1 c.2 x q) :
    ((q ^ (2 * (n+1)) * box n x q : ℝ) : ℂ) =
      (besselC (n+1) : ℂ) * fullNormalized (n+1) x q := by
  rw [box_log n hx hq, logRegion_integral hint, mul_sum, Complex.ofReal_sum,
    ← sum_slices n x q]
  exact sum_congr rfl fun i _ => by simpa only [slice, outside, Nat.cast_add, Nat.cast_one] using heq i

def raw (N k p : ℕ) (x q : ℝ) (w : Domain N) : ℂ :=
  activeWeight univ (sectorShift N k) (gapRate N k p) q w *
    laplaceCorner k p x q w univ

theorem slice_prefactor {N k p : ℕ} (hk : k ≤ p)
    (hr : besselC N * countMass N k p * ∏ j, gapRate N k p j = 1) (x q : ℝ) :
    expectedSlice N k p x q =
      tilt N k x q * ((q ^ Fintype.card (Gap N) : ℝ) : ℂ) *
        ∫ w, raw N k p x q w ∂sectorMeasure N := by
  have hrc : (besselC N : ℂ) * (countMass N k p : ℂ) *
      (∏ j, (gapRate N k p j : ℂ)) = 1 := by exact_mod_cast hr
  simp only [expectedSlice, min_eq_left hk, max_eq_right hk, fullSector,
    sectorIntegral, prod_mul_distrib, prod_const, card_univ, Complex.ofReal_pow, raw]
  calc
    _ = ((besselC N : ℂ) * (countMass N k p : ℂ) * (∏ j, (gapRate N k p j : ℂ))) *
        (tilt N k x q * (q : ℂ) ^ Fintype.card (Gap N) *
          ∫ w, raw N k p x q w ∂sectorMeasure N) := by unfold raw; ac_rfl
    _ = _ := by rw [hrc, one_mul]; rfl

theorem fullNormalized_cubic (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => fullNormalized n x q -
      ((bulkPolynomial n (Real.log x) q : ℂ) + meanJet n x q))
      =O[𝓝[>] 0] (fun q => q^4) :=
  ((normalized_cubic n hx).mono nhdsWithin_le_nhds).congr'
    ((fullNormalized_eq_near n hx).symm.mono fun _ h => congrArg (· - _) h) EventuallyEq.rfl

end
end LadderBox.Ordered

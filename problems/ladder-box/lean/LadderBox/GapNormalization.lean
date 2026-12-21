import LadderBox.GapExposure
import LadderBox.Expansion

/-!
# The ordered log-sector integral with the paper's gap rates
-/

namespace LadderBox.OrderedGaps

open Finset MeasureTheory

variable {n : ℕ}

theorem sum_abs_gapRate (k p : ℕ) {g : Gap n → ℝ} (hg : ∀ a, 0 ≤ g a) :
    (∑ i, (|position g false k i| + |position g true p i|)) =
      ∑ a, gapRate n k p a * g a :=
  sum_add_distrib.trans (laplace_exponent k hg p)

theorem spacing_integral_gapRate {k p : ℕ} (hkp : k ≤ p) (hpn : p ≤ n)
    (f : (Gap n → ℝ) → ℝ) :
    (∫ x in logSector (fun b => if b then p else k) n,
      Real.exp (-((∑ i, |x (false, i)|) + ∑ i, |x (true, i)|)) * f x) =
    ∫ g in positiveGaps n, (∏ a : Gap n, Real.exp (-(gapRate n k p a * g a))) *
        f (reconstruct (fun b => if b then p else k) n g) :=
  spacing_laplace_integral (hkp.trans hpn) hpn f

end LadderBox.OrderedGaps

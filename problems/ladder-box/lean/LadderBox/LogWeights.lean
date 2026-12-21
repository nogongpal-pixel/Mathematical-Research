import LadderBox.PhysicalSector

/-! # Real exponents of the continued product weights on a positive slice -/

noncomputable section
namespace LadderBox.OrderedGaps
open Real Finset

variable {n : ℕ} {q : ℝ}

def gammaExponent {ι : Type*} [Fintype ι] (β t : ι → ℝ) (q : ℝ) : ℝ :=
  ∑ i, (-t i + β i * q * log (t i))

theorem shiftedGamma_real_exp {ι : Type*} [Fintype ι] (β t : ι → ℝ) (q : ℝ) :
    shiftedGamma β (q : ℂ) t = (exp (gammaExponent β t q) : ℂ) := by
  simp only [shiftedGamma, gammaExponent, exp_sum, Complex.ofReal_prod, Complex.ofReal_exp,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]

/-- The Jacobian y cancels the negative unit in the gap-density exponent. -/
theorem one_gap_cancel (a g : ℝ) (hq : 0 < q) :
    Complex.exp (((a : ℂ) * q - 1) * (log (exp (-g / q)) : ℂ)) *
      (exp (-g/q) : ℂ) = (exp (-(a * g)) : ℂ) :=
  have he : (a * q - 1) * (-g / q) + (-g / q) = -(a * g) :=
    calc
      _ = a * (q * (-g / q)) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ hq.ne', mul_neg]
  calc
    _ = (exp ((a * q - 1) * (-g / q) + (-g / q)) : ℂ) := by
      simp only [log_exp, exp_add, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_sub, Complex.ofReal_one]
    _ = _ := by rw [he]

theorem gap_cancel (g r : Gap n → ℝ) (hq : 0 < q) :
    (∏ j, Complex.exp (((r j : ℂ) * q - 1) * (log (gapValue g q j) : ℂ))) *
      ((∏ j, gapValue g q j : ℝ) : ℂ) =
      (exp (-(∑ a, r a * g a)) : ℂ) := by
  rw [Complex.ofReal_prod, ← prod_mul_distrib, ← sum_neg_distrib, exp_sum,
    Complex.ofReal_prod]
  exact prod_congr rfl fun a _ => one_gap_cancel (r a) (g a) hq

def tiltExponent (n k : ℕ) (x q : ℝ) :=
  q * (2 * (k : ℝ) - n) * log x - n * Real.eulerMascheroniConstant * q

theorem tilt_real_exp (n k : ℕ) (x q : ℝ) :
    tilt n k x (q : ℂ) = (exp (tiltExponent n k x q) : ℂ) := by
  simp [tilt, tiltExponent]

def laplaceSum (k p : ℕ) (x : ℝ) (w : Domain n) :=
  ∑ i, log (faceRatio k p x w i univ)

theorem corner_real_exp (k p : ℕ) (x q : ℝ) (w : Domain n) :
    laplaceCorner k p x (q : ℂ) w univ = (exp (-2 * q * laplaceSum k p x w) : ℂ) := by
  simp [laplaceCorner, laplaceSum]

def sectorExponent (k p : ℕ) (x q : ℝ) (t : Option (Fin n) → ℝ) (g : Gap n → ℝ) :=
  tiltExponent n k x q + gammaExponent (sectorShift n k) t q + -
    (∑ a, gapRate n k p a * g a) + (-2 * q * laplaceSum k p x (t, gapValue g q))

theorem weighted_sector_exp (k p : ℕ) (x : ℝ) (hq : 0 < q)
    (t : Option (Fin n) → ℝ) (g : Gap n → ℝ) :
    tilt n k x q * (activeWeight univ (sectorShift n k) (gapRate n k p) q
      (t, gapValue g q) * laplaceCorner k p x q (t, gapValue g q) univ) *
      ((∏ a, gapValue g q a : ℝ) : ℂ) = (exp (sectorExponent k p x q t g) : ℂ) := by
  simp only [sectorExponent, exp_add, Complex.ofReal_mul, activeWeight,
    corner_real_exp, tilt_real_exp, shiftedGamma_real_exp]
  rw [← gap_cancel g (gapRate n k p) hq]
  ac_rfl

end LadderBox.OrderedGaps
end

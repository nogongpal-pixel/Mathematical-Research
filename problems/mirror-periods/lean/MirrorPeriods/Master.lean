module

public import MirrorPeriods.Frobenius
public import MirrorPeriods.Evaluation

/-!
# Integral exponentials of normalized constant terms

The theorem `master` concerns the actual multivariate formal series.
The substitution is mathlib's substitution of a series of zero constant
term into the rational exponential. Every integer multiple is allowed.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset

namespace MirrorPeriods.Lattice
open Gauss Specialization

abbrev QRing (α : Type) := MvPowerSeries α ℚ

variable {α ι : Type} {w : Wt α ι} {D : Set (ι → ℝ)} {P U : Ring α}

def rational : Ring α →+* QRing α := MvPowerSeries.map (Int.castRingHom ℚ)

def Integral (x : QRing α) : Prop := ∀ k, ∃ z : ℤ, (z:ℚ) = coeff k x

def expSeries (x : QRing α) : QRing α := PowerSeries.subst x (PowerSeries.exp ℚ)

def logarithm (w : Wt α ι) (P U : Ring α) (a : ℤ) : QRing α :=
  atOne (Euler.logSeries rational (moments w P U a))

theorem coeff_rational (x : Ring α) (k : α →₀ ℕ) :
    coeff k (rational x) = ((coeff k x : ℤ) : ℚ) := coeff_map _ _ _

theorem coeff_logarithm (w : Wt α ι) (P U : Ring α) (a : ℤ) (k : α →₀ ℕ) :
    coeff k (logarithm w P U a) =
      ∑ n ∈ range (k.degree+1), ((coeff k (moments w P U a n) : ℤ) : ℚ) / n := by
  simp [logarithm, coeff_atOne, Euler.logSeries, MvPowerSeries.algebraMap_apply,
    coeff_mul_C, coeff_rational, div_eq_mul_inv]

theorem filtered_log (w : Wt α ι) (P : Ring α) (hu : constantCoeff U = 0) (a : ℤ) :
    Filtered (Euler.logSeries rational (moments w P U a)) := by
  intro n
  rw [Euler.logSeries, PowerSeries.coeff_mk, rational]
  exact (order_moments w P hu a n).trans
    ((le_order_map _).trans (le_trans le_self_add le_order_mul))

theorem integral_atOne {f : Series α ℚ} (hf : ∀ n, Integral (PowerSeries.coeff n f)) :
    Integral (atOne f) := by
  intro k
  choose z hz using fun n => hf n k
  exact ⟨∑ n ∈ range (k.degree+1), z n, by simp only [coeff_atOne, Int.cast_sum, hz]⟩

theorem exp_eq (w : Wt α ι) (P : Ring α) (hu : constantCoeff U = 0) (a : ℤ) :
    atOne (Euler.exponential rational (moments w P U a)) = expSeries (logarithm w P U a) := by
  simpa only [PowerSeries.map_exp, Euler.exponential, logarithm, expSeries] using
    subst_atOne (filtered_log w P hu a) (Euler.logSeries_zero _ _) (PowerSeries.exp ℚ)

theorem master_contracting (hD : Contracting D) (hP : Supported w D P) (hc : constantCoeff P = 1)
    (hu : constantCoeff U = 0) (a : ℤ) :
    Integral (expSeries (logarithm w P U a)) := by
  rw [← exp_eq w P hu a]
  refine integral_atOne fun n k => ?_
  obtain ⟨x, hx⟩ := Euler.integral rational (glue α) (good_moments_contracting hD hP hc U a) n
  exact ⟨coeff k x, by rw [← hx, coeff_rational]⟩

theorem master (hD : Fano D) (hP : Supported w D P) (hc : constantCoeff P = 1)
    (hu : constantCoeff U = 0) (a : ℤ) :
    Integral (expSeries (logarithm w P U a)) :=
  master_contracting hD.contracting hP hc hu a

theorem logarithm_zero (w : Wt α ι) (P U : Ring α) (a : ℤ) :
    constantCoeff (logarithm w P U a) = 0 :=
  atOne_zero (Euler.logSeries_zero _ _)

theorem coeff_expSeries {x : QRing α} (h : constantCoeff x = 0) (k : α →₀ ℕ) :
    coeff k (expSeries x) =
      ∑ i ∈ range (k.degree+1), coeff k (x ^ i) / (i.factorial : ℚ) := by
  simp [expSeries, subst_finite h, div_eq_mul_inv, mul_comm]

theorem integral_iff (x : QRing α) : Integral x ↔ ∃ f : Ring α, rational f = x := by
  constructor
  · intro hx
    exact ⟨fun k => (hx k).choose, MvPowerSeries.ext fun k =>
      (coeff_rational _ _).trans (hx k).choose_spec⟩
  · exact fun ⟨f, h⟩ k => ⟨coeff k f, by rw [← h, coeff_rational]⟩

end MirrorPeriods.Lattice

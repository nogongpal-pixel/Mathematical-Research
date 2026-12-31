module

public import MirrorPeriods.SunsetExtra.AmbientKProduct

/-!
# Translation of the harmonic block by a formal exponential
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def bPack (f : ℕ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun i => (besselFactor i:ℂ) * f i

theorem bPack_coeff (f : ℕ → ℂ) (i : ℕ) :
    coeff i (bPack f) = (besselFactor i:ℂ) * f i :=
  coeff_mk _ _

theorem bPack_scale (T : ℂ) (i : ℕ) :
    (besselFactor i:ℂ) * T^i = jetPow (-2*T) i := by
  simp only [besselFactor, jetPow, mul_pow]
  push_cast
  ring

variable {n j : ℕ} {z : ℂ} {u : ℝ × ℝ}

theorem bPack_shift (hj : j ≤ n) (a I T : ℂ) (f : ℕ → ℂ)
    (hf : ∀ i ≤ j, f i = I^(n-i) * T^i) :
    coeff j (jetExp a * bPack f) = I^(n-j) * jetPow (a*I + -2*T) j := by
  rw [ps_coeff_mul, jetPow_add, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [jetExp_coeff, bPack_coeff, hf _ (Nat.sub_le j i),
    show n-(j-i) = n-j+i by omega, pow_add, ← bPack_scale]
  rw [jetPow, jetPow, mul_pow]
  ring

def ambientShift (n : ℕ) := 2 * Real.log (n:ℝ) - 2 * Real.eulerMascheroniConstant

theorem kArg_log (hn : 0 < n) (hz : 0 < z.re) (hu : 0 < u.1 ∧ 0 < u.2) :
    Complex.log (kArg n z u) =
      Complex.log z + logPair u - 2 * Real.log (n:ℝ) := by
  have he : kArg n z u = z * ((u.1*u.2/(n:ℝ)^2:ℝ):ℂ) := by
    rw [kArg, xyArg]
    push_cast
    ring
  obtain ⟨hx,hy⟩ := hu
  rw [he, Complex.log_mul_ofReal _ (by positivity) _ (kDomain_ne hz),
    Real.log_div (by positivity) (by positivity), Real.log_mul hx.ne' hy.ne',
    Real.log_pow, logPair]
  push_cast
  ring

def harmonicAtom (n : ℕ) (z : ℂ) (u : ℝ × ℝ) :=
  bPack fun i => bProduct n i (xyArg z u)

def decayingAtom (n : ℕ) (z : ℂ) (u : ℝ × ℝ) :=
  bPack fun i => kProduct n i z u

def sAtom (n : ℕ) (z : ℂ) (u : ℝ × ℝ) :=
  C (damp 1 u.1 * damp 1 u.2) * (jetExp (logPair u) * harmonicAtom n z u)

def kAtom (n : ℕ) (z : ℂ) (u : ℝ × ℝ) :=
  C (damp 1 u.1 * damp 1 u.2) * decayingAtom n z u

theorem kArg_shift (hn : 0 < n) (hz : 0 < z.re) (hu : 0 < u.1 ∧ 0 < u.2) :
    (Complex.log z + logPair u) * besselI (kArg n z u) + -2 * besselS (kArg n z u) =
      (ambientShift n:ℂ) * besselI (kArg n z u) + -2 * besselK (kArg n z u) := by
  rw [bessel_connection (kArg_pos hn hz hu), kFactor, kArg_log hn hz hu, ambientShift]
  push_cast
  ring

theorem bPack_connection (hn : 0 < n) (hj : j ≤ n) (hz : 0 < z.re)
    (hu : 0 < u.1 ∧ 0 < u.2) :
    coeff j (jetExp (Complex.log z + logPair u) * harmonicAtom n z u) =
      coeff j (jetExp (ambientShift n) * decayingAtom n z u) := by
  rw [harmonicAtom, decayingAtom, bPack_shift hj _ (besselI (kArg n z u))
    (besselS (kArg n z u)) _ (fun _ hi => bProduct_eq (hi.trans hj) _),
    bPack_shift hj _ (besselI (kArg n z u)) (besselK (kArg n z u))
      (fun i => kProduct n i z u) (fun _ _ => rfl)]
  rw [kArg_shift hn hz hu]

theorem atom_connection (hn : 0 < n) (hj : j ≤ n) (hz : 0 < z.re)
    (hu : 0 < u.1 ∧ 0 < u.2) :
    coeff j (jetExp (Complex.log z) * sAtom n z u) =
      coeff j (jetExp (ambientShift n) * kAtom n z u) := by
  rw [sAtom, kAtom, mul_left_comm (jetExp _) (C _), mul_left_comm (jetExp (ambientShift n))
    (C _), coeff_C_mul, coeff_C_mul]
  rw [← mul_assoc, ← jetExp_add, bPack_connection hn hj hz hu]

theorem sAtom_coeff (n j : ℕ) (z : ℂ) (u : ℝ × ℝ) :
    coeff j (sAtom n z u) =
      ∑ i ∈ range (j+1), (besselFactor i:ℂ) * chartIntegrand n i (j-i) 1 z u := by
  rw [sAtom, coeff_C_mul, mul_comm (jetExp _), ps_coeff_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [harmonicAtom, bPack_coeff, jetExp_coeff, chartIntegrand, lagPair_initial]
  ring

theorem kAtom_coeff (n j : ℕ) (z : ℂ) (u : ℝ × ℝ) :
    coeff j (kAtom n z u) = (besselFactor j:ℂ) * kIntegrand n j z u := by
  rw [kAtom, coeff_C_mul, decayingAtom, bPack_coeff, kIntegrand]
  ring

end MirrorPeriods.Sunset
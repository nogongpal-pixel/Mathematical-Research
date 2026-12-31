module

public import MirrorPeriods.SunsetExtra.AmbientJet

/-!
# Formal gamma moments and the rising factorial recurrence
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def prevLog : ℕ → ℝ → ℂ
  | 0 => fun _ => 0
  | k+1 => logAtom k

def lagPrev (a : ℂ) (m k : ℕ) (x : ℝ) :=
  damp a x * jetPow (a*x) m * prevLog k x

variable {a : ℂ} {x : ℝ}

theorem logAtom_deriv_all (k : ℕ) (hx : 0 < x) :
    HasDerivAt (logAtom k) ((x:ℂ)⁻¹ * prevLog k x) x := by
  cases k with
  | zero =>
    unfold logAtom
    simpa [prevLog] using hasDerivAt_const x (1:ℂ)
  | succ k => exact logAtom_deriv k hx

theorem lagPrev_int (ha : a.re = 1) (m k : ℕ) :
    Integrable (lagPrev a m k) posAxis := by
  cases k with
  | succ k => exact lagTerm_int ha m k
  | zero =>
  unfold lagPrev
  simp [prevLog]

theorem lagPrev_integral (a : ℂ) (m k : ℕ) :
    (∫ x, lagPrev a m k x ∂posAxis) = coeff k (X * lagJet a m) := by
  cases k with
  | succ k => rw [coeff_succ_X_mul]; exact (lagJet_coeff _ _ _).symm
  | zero =>
  simp [lagPrev, prevLog, coeff_zero_eq_constantCoeff_apply]

theorem lagTerm_deriv (a : ℂ) (m k : ℕ) (hx : 0 < x) :
    HasDerivAt (lagTerm a (m+1) k)
      (a * (lagTerm a m k x + lagPrev a m k x / ((m:ℂ)+1) - lagTerm a (m+1) k x)) x := by
  have hd := jetPow_deriv ((hasDerivAt_id' x).ofReal_comp.const_mul a) m
  convert! ((damp_deriv a x).mul hd).mul (logAtom_deriv_all k hx) using 1
  simp only [Pi.mul_apply, lagTerm, lagPrev, jetPow_succ, Complex.ofReal_one, mul_one]
  have hn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hm : (m:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  field_simp
  ring

theorem lagJet_step_coeff (ha : a.re = 1) (m k : ℕ) :
    coeff k (lagJet a (m+1)) =
      coeff k (lagJet a m) + coeff k (X * lagJet a m) / ((m:ℂ)+1) := by
  have h0 : lagTerm a (m+1) k 0 = 0 := by simp [lagTerm, jetPow]
  have hc : ContinuousWithinAt (lagTerm a (m+1) k) (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h0]
    exact lagTerm_zero ha m k
  have hi := (lagTerm_int ha m k).add ((lagPrev_int ha m k).div_const ((m:ℂ)+1))
  have hi' := hi.sub (lagTerm_int ha (m+1) k)
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc (fun _ hx => lagTerm_deriv a m k hx)
    (hi'.const_mul a) (lagTerm_top ha (m+1) k)
  erw [h0, sub_zero, integral_const_mul, integral_sub hi (lagTerm_int ha (m+1) k),
    integral_add (lagTerm_int ha m k) ((lagPrev_int ha m k).div_const ((m:ℂ)+1)),
    integral_div, lagPrev_integral, ← lagJet_coeff, ← lagJet_coeff] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (damp_ne ha))).symm

theorem lagJet_step (ha : a.re = 1) (m : ℕ) :
    lagJet a (m+1) = (1 + C (((m:ℂ)+1)⁻¹) * X) * lagJet a m := by
  ext k
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, lagJet_step_coeff ha]
  rw [div_eq_mul_inv, mul_comm _ (((m:ℂ)+1)⁻¹)]

/-- Integrating the logarithmic moments by parts removes all dependence
on the damping parameter from the normalized rising factorial. -/
theorem lagJet_eq (ha : a.re = 1) (m : ℕ) :
    lagJet a m = jetCast (rising m) * lagJet a 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
  rw [lagJet_step ha, ih, rising_succ, map_mul, mul_left_comm]
  simp [jetCast]
  ring

def lagReal : PowerSeries ℝ :=
  PowerSeries.mk fun k => ∫ x, Real.exp (-x) * ((Real.log x)^k / k.factorial) ∂posAxis

theorem lagJet_one : lagJet 1 0 = jetCast lagReal := by
  ext k
  rw [lagJet_coeff, jetCast_coeff, lagReal, coeff_mk, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [lagTerm, logAtom, jetPow, damp]

theorem lagReal_const : constantCoeff lagReal = 1 := by
  apply Complex.ofReal_injective
  rw [← coeff_zero_eq_constantCoeff_apply, ← jetCast_coeff, ← lagJet_one,
    coeff_zero_eq_constantCoeff_apply, lagJet_const rfl, Complex.ofReal_one]

theorem jetCast_inv {F : PowerSeries ℝ} (h : constantCoeff F ≠ 0) :
    (jetCast F)⁻¹ = jetCast (F⁻¹) := by
  have hc : constantCoeff (jetCast F) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, jetCast_coeff,
      coeff_zero_eq_constantCoeff_apply, Complex.ofReal_ne_zero]
    exact h
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc, ← map_mul,
    PowerSeries.inv_mul_cancel F h, map_one]

end MirrorPeriods.Sunset
module

public import MirrorPeriods.SunsetExtra.AmbientLogs
public import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Normalized powers and formal exponential identities
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def jetPow (z : ℂ) (k : ℕ) := z^k / (k.factorial:ℂ)

def jetExp (z : ℂ) := rescale z (PowerSeries.exp ℂ)

def jetCast : PowerSeries ℝ →+* PowerSeries ℂ := PowerSeries.map Complex.ofRealHom

@[simp] theorem jetCast_coeff (f : PowerSeries ℝ) (j : ℕ) :
    coeff j (jetCast f) = ((coeff j f:ℝ):ℂ) :=
  coeff_map _ _ _

theorem jetExp_coeff (z : ℂ) (j : ℕ) : coeff j (jetExp z) = jetPow z j := by
  rw [jetExp, coeff_rescale, coeff_exp, jetPow]
  simp [div_eq_mul_inv]

@[simp] theorem jetPow_zero (z : ℂ) : jetPow z 0 = 1 := by
  simp [jetPow]

@[simp] theorem jetExp_const (z : ℂ) : constantCoeff (jetExp z) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, jetExp_coeff, jetPow_zero]

theorem jetExp_add (z w : ℂ) : jetExp (z+w) = jetExp z * jetExp w :=
  (PowerSeries.exp_mul_exp_eq_exp_add z w).symm

theorem jetPow_add (z w : ℂ) (k : ℕ) :
    jetPow (z+w) k = ∑ i ∈ range (k+1), jetPow z i * jetPow w (k-i) := by
  rw [← jetExp_coeff, jetExp_add, ps_coeff_mul]
  simp_rw [jetExp_coeff]

theorem jetPow_succ (z : ℂ) (k : ℕ) :
    jetPow z (k+1) = z * jetPow z k / ((k:ℂ)+1) := by
  rw [jetPow, jetPow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ']
  rw [mul_comm ((k:ℂ)+1), ← div_div, ← mul_div_assoc]

theorem jetPow_deriv {f : ℝ → ℂ} {a : ℂ} {x : ℝ} (hf : HasDerivAt f a x) (k : ℕ) :
    HasDerivAt (fun t => jetPow (f t) (k+1)) (a * jetPow (f x) k) x := by
  convert! ((hf.pow (k+1)).div_const ((k+1).factorial:ℂ)) using 1
  rw [jetPow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
  have hn : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hm : (k.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

def logAtom (k : ℕ) (x : ℝ) := jetPow (Real.log x) k

theorem logAtom_deriv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logAtom (k+1)) ((x:ℂ)⁻¹ * logAtom k x) x := by
  have hd := jetPow_deriv (Real.hasDerivAt_log hx.ne').ofReal_comp k
  simpa only [logAtom, Complex.ofReal_inv] using! hd

theorem logAtom_norm (k : ℕ) (x : ℝ) : ‖logAtom k x‖ = logSize k x := by
  rw [logAtom, jetPow, logSize, norm_div, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]

def damp (a : ℂ) (x : ℝ) := a * Complex.exp (-a*x)

def lagTerm (a : ℂ) (m k : ℕ) (x : ℝ) :=
  damp a x * jetPow (a*x) m * logAtom k x

def lagJet (a : ℂ) (m : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => ∫ x, lagTerm a m k x ∂posAxis

theorem lagJet_coeff (a : ℂ) (m k : ℕ) :
    coeff k (lagJet a m) = ∫ x, lagTerm a m k x ∂posAxis :=
  coeff_mk _ _

@[fun_prop] theorem damp_cont (a : ℂ) : Continuous (damp a) := by
  unfold damp; fun_prop

theorem damp_deriv (a : ℂ) (x : ℝ) : HasDerivAt (damp a) (-a*damp a x) x := by
  convert! (((hasDerivAt_id' x).ofReal_comp.const_mul (-a)).cexp.const_mul a) using 1
  rw [damp, Complex.ofReal_one]
  ring

variable {a : ℂ}

theorem damp_norm (ha : a.re = 1) (x : ℝ) : ‖damp a x‖ = ‖a‖ * Real.exp (-x) := by
  simp [damp, Complex.norm_exp, ha]

theorem lagTerm_norm (ha : a.re = 1) (m k : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖lagTerm a m k x‖ =
      ‖a‖^(m+1) / (m.factorial:ℝ) * logMass m k 1 x := by
  rw [lagTerm, norm_mul, norm_mul, damp_norm ha, jetPow, norm_div, norm_pow,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_natCast,
    logAtom_norm, logMass, mul_pow, pow_succ, neg_one_mul]
  ring

@[fun_prop] theorem lagTerm_measurable (a : ℂ) (m k : ℕ) :
    Measurable (lagTerm a m k) := by
  unfold lagTerm logAtom jetPow
  fun_prop

theorem lagTerm_int (ha : a.re = 1) (m k : ℕ) :
    Integrable (lagTerm a m k) posAxis := by
  refine ((logMass_int m k zero_lt_one).const_mul (‖a‖^(m+1) / (m.factorial:ℝ))).mono'
    (lagTerm_measurable _ _ _).aestronglyMeasurable ?_
  exact ae_posAxis.mono fun _ hx => (lagTerm_norm ha m k hx).le

theorem lagTerm_top (ha : a.re = 1) (m k : ℕ) :
    Tendsto (lagTerm a m k) atTop (𝓝 0) := by
  have ht := (logMass_top m k zero_lt_one).const_mul (‖a‖^(m+1) / (m.factorial:ℝ))
  rw [mul_zero] at ht
  exact squeeze_zero_norm' ((eventually_gt_atTop (0:ℝ)).mono fun _ hx =>
    (lagTerm_norm ha m k hx).le) ht

theorem lagTerm_zero (ha : a.re = 1) (m k : ℕ) :
    Tendsto (lagTerm a (m+1) k) (𝓝[>] 0) (𝓝 0) := by
  have ht := (logMass_zero m k 1).const_mul (‖a‖^(m+1+1) / (↑(m+1).factorial:ℝ))
  rw [mul_zero] at ht
  exact squeeze_zero_norm' (eventually_mem_set.mpr self_mem_nhdsWithin |>.mono
    fun _ hx => (lagTerm_norm ha (m+1) k hx).le) ht

theorem damp_ne (ha : a.re = 1) : a ≠ 0 := by
  intro h
  simp [h] at ha

theorem lagJet_const (ha : a.re = 1) : constantCoeff (lagJet a 0) = 1 := by
  have hn : (-a).re < 0 := by simp [ha]
  simp only [lagJet, constantCoeff_mk, lagTerm, logAtom, jetPow_zero, mul_one, damp, posAxis,
    integral_const_mul, integral_exp_mul_complex_Ioi hn]
  simp [damp_ne ha]

end MirrorPeriods.Sunset
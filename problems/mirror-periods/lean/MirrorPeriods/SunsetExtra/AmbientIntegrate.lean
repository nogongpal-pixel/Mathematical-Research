module

public import MirrorPeriods.SunsetExtra.AmbientTranslate
public import MirrorPeriods.SunsetExtra.AmbientSeries

/-!
# Averaging the connection formula coefficient by coefficient
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


/-- Power series attached to the decaying products. -/
def kJet (n : ℕ) (z : ℂ) := bPack fun j => kTerm n j z

def JetQuadrature (F : ℝ × ℝ → PowerSeries ℂ) (A : PowerSeries ℂ) :=
  ∀ j, Integrable (fun u => coeff j (F u)) quadrant ∧
    (∫ u, coeff j (F u) ∂quadrant) = coeff j A

theorem JetQuadrature.mul {F : ℝ × ℝ → PowerSeries ℂ} {A : PowerSeries ℂ}
    (h : JetQuadrature F A) (P : PowerSeries ℂ) (j : ℕ) :
    (∫ u, coeff j (P * F u) ∂quadrant) = coeff j (P * A) := by
  have hi (i : ℕ) := (h (j-i)).1.const_mul (coeff i P)
  simp_rw [ps_coeff_mul]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, (h (j-i)).2]

variable {n j : ℕ} {z : ℂ}

theorem sAtom_integral (hn : 0 < n) (hs : spread z < 1) :
    JetQuadrature (sAtom n z) (rawJet n 1 z) := by
  intro j
  have hi (i : ℕ) :=
    (chart_int hn Complex.one_re i (j-i) hs).const_mul (besselFactor i:ℂ)
  simp_rw [sAtom_coeff]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), rawJet_coeff]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, chartTerm, one_pow, one_mul]

theorem kAtom_integral (hn : 0 < n) (hz : 0 < z.re) (hs : spread z < 1) :
    JetQuadrature (kAtom n z) (kJet n z) := by
  intro j
  simp_rw [kAtom_coeff]
  refine ⟨(kIntegrand_int hn j hz hs).const_mul _, ?_⟩
  rw [integral_const_mul, kJet, bPack_coeff, kTerm]

theorem jet_connection (hn : 0 < n) (hj : j ≤ n) (hz : 0 < z.re) (hs : spread z < 1) :
    coeff j (jetExp (Complex.log z) * rawJet n 1 z) =
      coeff j (jetExp (ambientShift n) * kJet n z) := by
  rw [← (sAtom_integral hn hs).mul, ← (kAtom_integral hn hz hs).mul]
  exact integral_congr_ae (ae_quadrant.mono fun _ hu => atom_connection hn hj hz hu)

/-- Real leading series exp((2 log n - 2 γ)h) / Γ(1+h)²,
where the gamma coefficients are logarithmic Laplace moments. -/
def ambientLeadJet (n : ℕ) :=
  (lagReal^2)⁻¹ * rescale (ambientShift n) (PowerSeries.exp ℝ)

def ambientLead (n j : ℕ) := coeff j (ambientLeadJet n)

theorem ambientLead_zero (n : ℕ) : ambientLead n 0 = 1 := by
  rw [ambientLead, coeff_zero_eq_constantCoeff_apply, ambientLeadJet, map_mul,
    constantCoeff_inv, map_pow, lagReal_const,
    ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply]
  simp

theorem jetCast_exp (r : ℝ) :
    jetCast (rescale r (PowerSeries.exp ℝ)) = jetExp r := by
  ext i
  rw [jetCast_coeff, jetExp_coeff, coeff_rescale, coeff_exp, jetPow]
  simp [div_eq_mul_inv]

theorem ambientLeadJet_cast (n : ℕ) :
    jetCast (ambientLeadJet n) = ((lagJet 1 0)^2)⁻¹ * jetExp (ambientShift n) := by
  rw [ambientLeadJet, map_mul, jetCast_exp, lagJet_one, ← map_pow,
    jetCast_inv (by simp [lagReal_const])]

def ambientTwist (n j : ℕ) (z : ℂ) :=
  ∑ i ∈ range (j+1), jetPow (Complex.log z) i * ambientExt n (j-i) z

theorem ambientTwist_chart (hn : 0 < n) (hj : j ≤ n) (hs : spread z < 1) :
    ambientTwist n j z =
      coeff j (((lagJet 1 0)^2)⁻¹ * (jetExp (Complex.log z) * rawJet n 1 z)) := by
  have h : z ∈ ambientDomain 1 := by simpa [ambientDomain]
  rw [ambientTwist, mul_left_comm, ps_coeff_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [jetExp_coeff, ambientExt_chart hn ((Nat.sub_le j i).trans hj) Complex.one_re h,
    ambientChart]

theorem ambientTwist_integral (hn : 0 < n) (hj : j ≤ n)
    (hz : 0 < z.re) (hs : spread z < 1) :
    ambientTwist n j z = coeff j (jetCast (ambientLeadJet n) * kJet n z) := by
  rw [ambientTwist_chart hn hj hs, ambientLeadJet_cast, mul_assoc, ps_coeff_mul,
    ps_coeff_mul (((lagJet 1 0)^2)⁻¹) (jetExp (ambientShift n) * kJet n z)]
  refine sum_congr rfl fun i _ => ?_
  rw [jet_connection hn ((Nat.sub_le j i).trans hj) hz hs]

theorem ambientTwist_expansion (hn : 0 < n) (hj : j ≤ n)
    (hz : 0 < z.re) (hs : spread z < 1) :
    ambientTwist n j z =
      ∑ i ∈ range (j+1), (besselFactor i:ℂ) * kTerm n i z * (ambientLead n (j-i):ℂ) := by
  rw [ambientTwist_integral hn hj hz hs, mul_comm, ps_coeff_mul]
  simp only [kJet, bPack_coeff, jetCast_coeff, ambientLead]

theorem kTerm_zero (hn : 0 < n) (hz : 0 < z.re) (hs : spread z < 1) :
    kTerm n 0 z = ambientExt n 0 z := by
  have h := ambientTwist_expansion hn (Nat.zero_le n) hz hs
  simpa [ambientTwist, ambientLead_zero] using h.symm

def ambientRegular (n j : ℕ) (z : ℂ) :=
  ∑ i ∈ (range (j+1)).erase 0,
    (besselFactor i:ℂ) * kTerm n i z * (ambientLead n (j-i):ℂ)

theorem ambientRegular_analytic (hn : 0 < n) (j : ℕ) :
    AnalyticAt ℂ (ambientRegular n j) 1 := by
  refine analyticAt_fun_sum _ (fun i hi => ?_)
  exact (analyticAt_const.mul (kTerm_analytic hn (Nat.pos_of_ne_zero
    (mem_erase.mp hi).1))).mul analyticAt_const

theorem ambientRegular_eq (hn : 0 < n) (hj : j ≤ n)
    (hz : 0 < z.re) (hs : spread z < 1) :
    ambientRegular n j z =
      ambientTwist n j z - (ambientLead n j:ℂ) * ambientExt n 0 z := by
  rw [ambientRegular, ambientTwist_expansion hn hj hz hs,
    ← add_sum_erase _ _ (show 0 ∈ range (j+1) by simp), kTerm_zero hn hz hs]
  simp only [besselFactor_zero, Complex.ofReal_one, one_mul, Nat.sub_zero]
  ring

end MirrorPeriods.Sunset
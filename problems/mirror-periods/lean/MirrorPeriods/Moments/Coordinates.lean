module

public import MirrorPeriods.Moments.Specialize

/-!
# The normalized hypergeometric logarithm as a limit of grid models
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

open Filter PowerSeries PowerSeries.WithPiTopology
open scoped Topology

def period (s : List ℝ) : PS := mk (prodAt poch s)
def companion (s : List ℝ) : PS := mk (fun m => prodAt poch s m * sumAt harm s m)
def logMap (s : List ℝ) := quotient (prodAt poch s) (sumAt harm s)
def unitMap (s : List ℝ) := exponential (logMap s)

@[simp] theorem poch_zero (a : ℝ) : poch a 0 = 1 := by simp [poch]
@[simp] theorem harm_zero (a : ℝ) : harm a 0 = 0 := by simp [harm]
@[simp] theorem prodAt_zero (s : List ℝ) : prodAt poch s 0 = 1 := by simp [prodAt]
@[simp] theorem sumAt_zero (s : List ℝ) : sumAt harm s 0 = 0 := by simp [sumAt]
@[simp] theorem period_const (s : List ℝ) : constantCoeff (period s) = 1 := by simp [period]
@[simp] theorem logMap_zero (s : List ℝ) : constantCoeff (logMap s) = 0 := by
  exact quotient_zero (sumAt_zero s) _
@[simp] theorem unitMap_const (s : List ℝ) : constantCoeff (unitMap s) = 1 := by exact const_exp _ (logMap_zero s)

theorem logMap_mul (s : List ℝ) : logMap s * period s = companion s := by
  rw [logMap, quotient, period, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one,
    companion]
theorem unitMap_θ (s : List ℝ) : θ (unitMap s) = unitMap s * θ (logMap s) := by exact θ_exp _ (logMap_zero s)

structure Chart (S : ℝ → List ℝ) (s : List ℝ) : Prop where
  poch : ∀ m, Tendsto (fun q => prodAt (qPoch q) (S q) m) fromBelow (𝓝 (prodAt Moments.poch s m))
  harm : ∀ m, Tendsto (fun q => (1-q)*sumAt (qHarm q) (S q) m)
    fromBelow (𝓝 (sumAt Moments.harm s m))

variable {S : ℝ → List ℝ} {s : List ℝ} {u : ℝ → ℝ} {a : ℝ}

theorem chart_nil : Chart (fun _ => []) [] := by
  exact ⟨fun _ => tendsto_const_nhds, fun _ => by simp [sumAt]⟩

theorem Chart.cons (h : Chart S s) (hu : Direction u a) (ha : 0 < a) :
    Chart (fun q => u q :: S q) (a :: s) := by
  exact ⟨fun m => (hu.poch_lim m).mul (h.poch m), fun m => by
    simpa only [sumAt_cons, mul_add] using (hu.harm_lim ha m).add (h.harm m)⟩

theorem Chart.limit (h : Chart S s) :
    Tendsto (fun q => qLog q (S q)) fromBelow (𝓝 (logMap s)) := by
  apply lim_division
  · exact (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => by
      simpa only [coeff_mk] using (h.poch m).mul (h.harm m)
  · exact (tendsto_iff_coeff_tendsto ℝ _ _ _).mpr fun m => by simpa only [coeff_mk] using h.poch m
  simp

end MirrorPeriods.Moments

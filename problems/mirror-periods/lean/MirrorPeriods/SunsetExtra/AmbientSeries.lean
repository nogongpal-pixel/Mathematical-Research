module

public import MirrorPeriods.SunsetExtra.AmbientChart

/-!
# Assembly and normalization of the holomorphic ambient charts
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory


def rawJet (n : ℕ) (a z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => ∑ i ∈ range (j+1), (besselFactor i:ℂ) * chartTerm n i (j-i) a z

def ambientChart (n j : ℕ) (a z : ℂ) :=
  coeff j (((lagJet a 0)^2)⁻¹ * rawJet n a z)

theorem rawJet_coeff (n j : ℕ) (a z : ℂ) : coeff j (rawJet n a z) =
    ∑ i ∈ range (j+1), (besselFactor i:ℂ) * chartTerm n i (j-i) a z :=
  coeff_mk _ _

variable {n j : ℕ} {a z : ℂ}

theorem rawJet_analytic (hn : 0 < n) (ha : a.re = 1) (j : ℕ) :
    AnalyticOnNhd ℂ (fun z => coeff j (rawJet n a z)) (ambientDomain a) := by
  intro z hz
  simp_rw [rawJet_coeff]
  exact analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul (chart_analytic hn ha i _ z hz))

theorem ambientChart_analytic (hn : 0 < n) (ha : a.re = 1) (j : ℕ) :
    AnalyticOnNhd ℂ (ambientChart n j a) (ambientDomain a) := by
  intro z hz
  unfold ambientChart
  simp_rw [ps_coeff_mul]
  exact analyticAt_fun_sum _ (fun _ _ => analyticAt_const.mul (rawJet_analytic hn ha _ z hz))

theorem rawJet_sum (hn : 0 < n) (ha : a.re = 1) (hj : j ≤ n)
    (hz : z ∈ smallDomain a) :
    HasSum (fun m => coeff j (((lagJet a 0)^2) * jetCast (ambientSeries n m)) * z^m)
      (coeff j (rawJet n a z)) := by
  rw [rawJet_coeff]
  have hs := hasSum_sum (s := range (j+1)) fun i _ =>
    (chart_sum hn ha i (j-i) hz).mul_left (besselFactor i:ℂ)
  refine hs.congr_fun fun m => ?_
  have he : (lagJet a 0)^2 * jetCast (ambientSeries n m) =
      jetCast (harmonicBlock n m) * (lagJet a m)^2 := by
    rw [ambientSeries, lagJet_eq ha m, map_mul, map_pow]
    ring
  rw [he, ps_coeff_mul, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := (Nat.le_of_lt_succ (mem_range.mp hi)).trans hj
  rw [jetCast_coeff, harmonicBlock_coeff hi', Complex.ofReal_mul]
  ring

theorem ambientChart_sum (hn : 0 < n) (ha : a.re = 1) (hj : j ≤ n)
    (hz : z ∈ smallDomain a) :
    HasSum (fun m => (ambientCoeff n m j:ℂ) * z^m) (ambientChart n j a z) := by
  rw [ambientChart, ps_coeff_mul]
  have hs := hasSum_sum (s := range (j+1)) fun i _ =>
    (rawJet_sum hn ha ((Nat.sub_le j i).trans hj) hz).mul_left
      (coeff i (((lagJet a 0)^2)⁻¹))
  refine hs.congr_fun fun m => ?_
  have he : ((lagJet a 0)^2)⁻¹ * ((lagJet a 0)^2 * jetCast (ambientSeries n m)) =
      jetCast (ambientSeries n m) := by
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [lagJet_const ha]), one_mul]
  rw [ambientCoeff, ← jetCast_coeff]
  conv_lhs => rw [← he, ps_coeff_mul, sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem ambientChart_zero (a : ℂ) : 0 ∈ ambientDomain a :=
  smallDomain_subset a (smallDomain_zero a)

theorem ambientChart_glue {b : ℂ} (hn : 0 < n) (hj : j ≤ n)
    (ha : a.re = 1) (hb : b.re = 1) :
    Set.EqOn (ambientChart n j a) (ambientChart n j b) (ambientDomain a ∩ ambientDomain b) := by
  refine ((ambientChart_analytic hn ha j).mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    ((ambientChart_analytic hn hb j).mono Set.inter_subset_right)
    ((ambientDomain_convex a).inter (ambientDomain_convex b)).isPreconnected
    ⟨ambientChart_zero a, ambientChart_zero b⟩ ?_
  filter_upwards [(smallDomain_open a).mem_nhds (smallDomain_zero a),
    (smallDomain_open b).mem_nhds (smallDomain_zero b)] with t hta htb
  exact (ambientChart_sum hn ha hj hta).unique (ambientChart_sum hn hb hj htb)

/-- All admissible damping choices give the same function on the slit plane. -/
def ambientExt (n j : ℕ) (z : ℂ) : ℂ := by
  classical
  exact if hz : 1-z ∈ Complex.slitPlane then
    ambientChart n j (damping_exists hz).choose z else 0

theorem ambientExt_chart (hn : 0 < n) (hj : j ≤ n) (ha : a.re = 1)
    (hz : z ∈ ambientDomain a) : ambientExt n j z = ambientChart n j a z := by
  have hs := ambientDomain_slit ha hz
  rw [ambientExt, dite_eq_left hs]
  exact ambientChart_glue hn hj (damping_exists hs).choose_spec.1 ha
    ⟨(damping_exists hs).choose_spec.2,hz⟩

theorem ambientExt_analytic (hn : 4 ≤ n) (hj : j < n) :
    AnalyticOnNhd ℂ (ambientExt n j) {z | 1-z ∈ Complex.slitPlane} := by
  intro z hz
  obtain ⟨a,ha,hz'⟩ := damping_exists hz
  refine (ambientChart_analytic (by omega : 0 < n) ha j z hz').congr ?_
  filter_upwards [(ambientDomain_open a).mem_nhds hz'] with w hw
  exact (ambientExt_chart (by omega) hj.le ha hw).symm

theorem ambientExt_hasSum (hn : 4 ≤ n) (hj : j < n) (hz : ‖z‖ < 1) :
    HasSum (fun m => (ambientCoeff n m j:ℂ) * z^m) (ambientExt n j z) := by
  have h : z ∈ smallDomain 1 := by simpa [smallDomain]
  rw [ambientExt_chart (by omega) hj.le Complex.one_re (smallDomain_subset _ h)]
  exact ambientChart_sum (by omega) Complex.one_re hj.le h

theorem ambientExt_series (hn : 4 ≤ n) (hj : j < n) (hz : ‖z‖ < 1) :
    ambientExt n j z = ambient n j z :=
  (ambientExt_hasSum hn hj hz).tsum_eq.symm

end MirrorPeriods.Sunset
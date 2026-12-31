module

public import MirrorPeriods.SunsetExtra.ReflectionCap

/-!
# Simultaneous rotation and the exact tail of the normalized squared norm
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Real
open scoped Topology

def reflectionMean {n : ℕ} (x : Angles n) : ℂ := walk x / (n:ℂ)

def reflectionTail (n : ℕ) (u : ℝ) : ℝ :=
  ∫ x, if u < scaled x then (1:ℝ) else 0 ∂torus n

variable {n : ℕ} {a : ℝ}

@[fun_prop] theorem continuous_reflectionMean : Continuous (reflectionMean (n := n)) :=
  continuous_walk.div_const _

theorem reflectionMean_norm (x : Angles n) : ‖reflectionMean x‖^2 = scaled x := by
  rw [reflectionMean,norm_div,Complex.norm_natCast,div_pow]; rfl

theorem reflectionMean_rotate (x : Angles n) (t : Phase) :
    reflectionMean ((fun _ => t) + x) = step t * reflectionMean x := by
  simp only [reflectionMean,walk,Pi.add_apply,step_add,← Finset.mul_sum,mul_div_assoc]

theorem tail_integrable (n : ℕ) (u : ℝ) :
    Integrable (fun x => if u < scaled x then (1:ℝ) else 0) (torus n) := by
  exact (integrable_const 1).indicator (measurableSet_lt measurable_const continuous_scaled.measurable)

theorem reflectionTail_nonneg (n : ℕ) (u : ℝ) : 0 ≤ reflectionTail n u :=
  integral_nonneg fun _ => by split <;> norm_num

theorem reflectionTail_le (n : ℕ) (u : ℝ) : reflectionTail n u ≤ 1 := by
  have h := integral_mono (tail_integrable n u) (integrable_const 1)
    (show (fun x => if u < scaled x then (1:ℝ) else 0) ≤ fun _ => 1 from fun _ => by
      dsimp
      split <;> norm_num)
  simpa [reflectionTail] using h

theorem reflectionTail_antitone (n : ℕ) : Antitone (reflectionTail n) := by
  intro u v huv
  apply integral_mono (tail_integrable n v) (tail_integrable n u)
  intro x
  dsimp
  split_ifs <;> linarith

@[fun_prop] theorem reflectionTail_measurable (n : ℕ) : Measurable (reflectionTail n) :=
  (reflectionTail_antitone n).measurable

def rotationSlice (a : ℝ) (x : Angles n) (t : Phase) : ℝ :=
  capWeight a (step t * reflectionMean x).re

theorem rotationSlice_integral (ha : 0 < a) (x : Angles n) :
    (∫ t, rotationSlice a x t ∂angular) =
      (1/2) * (if a^2 < scaled x then (1:ℝ) else 0) := by
  unfold rotationSlice
  rw [cap_rotation ha,← reflectionMean_norm]
  simp only [sq_lt_sq₀ ha.le (norm_nonneg _),mul_ite,mul_one,mul_zero]

theorem rotationSlice_integrable (n : ℕ) (ha : 0 < a) :
    Integrable (Function.uncurry (rotationSlice (n := n) a)) ((torus n).prod angular) := by
  have hm : Measurable (Function.uncurry (rotationSlice (n := n) a)) := by
    apply (measurable_capWeight a).comp
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun x => cap_rotation_integrable ha (reflectionMean x)),?_⟩
  apply ((tail_integrable n (a^2)).const_mul (1/2)).congr
  apply Eventually.of_forall
  intro x
  simp only [Function.uncurry_apply_pair,Real.norm_eq_abs]
  have h (t : Phase) : 0 ≤ rotationSlice a x t := capWeight_nonneg ha _
  simp only [abs_of_nonneg (h _),rotationSlice_integral ha]

theorem rotationSlice_other (a : ℝ) (t : Phase) (n : ℕ) :
    (∫ x, rotationSlice a x t ∂torus n) =
      ∫ x, capWeight a (reflectionMean x).re ∂torus n := by
  unfold rotationSlice
  simp only [← reflectionMean_rotate]
  exact integral_add_left_eq_self (fun x => capWeight a (reflectionMean x).re) (fun _ => t)

/-- Axial cap transform on the normalized Haar probability measure. -/
theorem reflectionTail_cap (n : ℕ) (ha : 0 < a) :
    reflectionTail n (a^2) = 2 * ∫ x, capWeight a (reflectionMean x).re ∂torus n := by
  have he := integral_integral_swap (rotationSlice_integrable n ha)
  simp only [rotationSlice_other,rotationSlice_integral ha,integral_const_mul,integral_const,
    probReal_univ,one_smul] at he
  unfold reflectionTail
  linarith only [he]

theorem rotationCap_integrable (n : ℕ) (ha : 0 < a) :
    Integrable (fun x => capWeight a (reflectionMean x).re) (torus n) := by
  obtain ⟨t,ht⟩ := (rotationSlice_integrable n ha).prod_left_ae.exists
  have hm : Measurable (fun x : Angles n => capWeight a (reflectionMean x).re) := by
    fun_prop
  apply ((measurePreserving_add_left (torus n) (fun _ => t)).integrable_comp
    hm.aestronglyMeasurable).mp
  simpa only [Function.comp_def,reflectionMean_rotate,Function.uncurry_apply_pair,rotationSlice] using ht

end MirrorPeriods.Sunset

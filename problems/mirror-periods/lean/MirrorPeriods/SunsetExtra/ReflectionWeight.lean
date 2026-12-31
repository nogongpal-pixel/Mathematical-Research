module

public import MirrorPeriods.SunsetExtra.ReflectionArc

/-!
# The integrable inverse square-root weight on the unit ball
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Real Set MeasureTheory Filter
open scoped Topology

def reflectionWeight {n : ℕ} (y : Fin n → ℝ) : ℝ := (√(1 - reflectionNormSq y))⁻¹

variable {n : ℕ}

@[fun_prop] theorem continuous_reflectionNormSq : Continuous (reflectionNormSq (n := n)) := by
  unfold reflectionNormSq
  fun_prop

theorem reflectionBall_open (n : ℕ) : IsOpen (reflectionBall n) :=
  isOpen_lt continuous_reflectionNormSq continuous_const

theorem reflectionBall_measurable (n : ℕ) : MeasurableSet (reflectionBall n) :=
  (reflectionBall_open n).measurableSet

theorem reflectionNormSq_nonneg (y : Fin n → ℝ) : 0 ≤ reflectionNormSq y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem reflectionNormSq_coord (y : Fin n → ℝ) (i : Fin n) :
    (y i)^2 ≤ reflectionNormSq y :=
  Finset.single_le_sum (f := fun i => (y i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem reflectionBall_coord {y : Fin n → ℝ} (hy : y ∈ reflectionBall n) (i : Fin n) :
    |y i| < 1 := by
  apply abs_lt_of_sq_lt_sq _ zero_le_one
  rw [one_pow]; exact (reflectionNormSq_coord y i).trans_lt hy

theorem reflectionBall_finite (n : ℕ) : volume (reflectionBall n) < ⊤ := by
  apply Bornology.IsBounded.measure_lt_top
  apply (Metric.isBounded_ball (x := 0) (r := 1)).subset
  intro y hy
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
  exact fun i => (Real.norm_eq_abs _).trans_lt (reflectionBall_coord hy i)

@[fun_prop] theorem reflectionWeight_measurable : Measurable (reflectionWeight (n := n)) := by
  unfold reflectionWeight
  fun_prop

theorem reflectionWeight_nonneg (y : Fin n → ℝ) : 0 ≤ reflectionWeight y :=
  inv_nonneg.mpr (sqrt_nonneg _)

theorem reflectionWeight_zero {y : Fin n → ℝ} (hy : y ∉ reflectionBall n) :
    reflectionWeight y = 0 := by
  have h : 1 ≤ reflectionNormSq y := not_lt.mp hy
  rw [reflectionWeight, sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h),inv_zero]

theorem reflectionNormSq_cons (t : ℝ) (y : Fin n → ℝ) :
    reflectionNormSq (Fin.cons t y : Fin (n+1) → ℝ) = t^2 + reflectionNormSq y := by
  simp [reflectionNormSq,Fin.sum_univ_succ]

theorem reflectionWeight_cons (t : ℝ) (y : Fin n → ℝ) :
    reflectionWeight (Fin.cons t y : Fin (n+1) → ℝ) = arcWeight (1-reflectionNormSq y) t := by
  rw [reflectionWeight,reflectionNormSq_cons,arcWeight,add_comm,← sub_sub]

def prependCoord (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

theorem prependCoord_apply (t : ℝ) (y : Fin n → ℝ) :
    prependCoord n (t,y) = Fin.cons t y := by
  simp [prependCoord,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

theorem prependCoord_preserving (n : ℕ) :
    MeasurePreserving (prependCoord n) (volume.prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

theorem weighted_slice (y : Fin n → ℝ) (a : ℝ) :
    (∫ t, reflectionWeight (Fin.cons t y : Fin (n+1) → ℝ) * a) =
      if reflectionNormSq y < 1 then π * a else 0 := by
  simp only [reflectionWeight_cons,integral_mul_const,arc_integral,sub_pos]
  split <;> simp

theorem reflection_tail_integrable (g : (Fin n → ℝ) → ℝ)
    (hg : Measurable g) (hi : IntegrableOn g (reflectionBall n)) :
    Integrable (fun y : Fin (n+1) → ℝ => reflectionWeight y * g (Fin.tail y)) := by
  rw [← (prependCoord_preserving n).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hm : Measurable (fun y : Fin (n+1) → ℝ => reflectionWeight y * g (Fin.tail y)) := by
    apply reflectionWeight_measurable.mul
    apply hg.comp
    exact measurable_pi_iff.mpr (fun i => measurable_pi_apply i.succ)
  apply (integrable_prod_iff' (hm.comp (prependCoord n).measurable).aestronglyMeasurable).mpr
  simp only [Function.comp_apply,prependCoord_apply,Fin.tail_cons]
  constructor
  · apply Eventually.of_forall
    intro y
    simp only [reflectionWeight_cons]
    exact (arc_integrable _).mul_const _
  have hf := (integrable_indicator_iff (reflectionBall_measurable n)).mpr hi.norm
  apply (hf.const_mul π).congr
  apply Eventually.of_forall
  intro y
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (reflectionWeight_nonneg _),weighted_slice]
  by_cases h : reflectionNormSq y < 1 <;> simp [indicator,reflectionBall,h]

theorem reflectionWeight_integral (n : ℕ) (g : (Fin n → ℝ) → ℝ)
    (hg : Measurable g) (hi : IntegrableOn g (reflectionBall n)) :
    (∫ y : Fin (n+1) → ℝ, reflectionWeight y * g (Fin.tail y)) =
      π * ∫ y in reflectionBall n, g y := by
  have hh := ((prependCoord_preserving n).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)).mpr (reflection_tail_integrable g hg hi)
  rw [← (prependCoord_preserving n).integral_comp']
  erw [integral_prod_symm _ hh,← integral_indicator (reflectionBall_measurable n),← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [Function.comp_apply,prependCoord_apply,Fin.tail_cons,weighted_slice]
  by_cases h : reflectionNormSq y < 1 <;> simp [indicator,reflectionBall,h]

theorem reflectionWeight_integrable (n : ℕ) :
    Integrable (reflectionWeight (n := n)) := by
  cases n with
  | zero =>
    simp
  | succ n =>
    simpa using reflection_tail_integrable (n := n) (fun _ => 1) measurable_const
      (integrableOn_const (reflectionBall_finite n).ne)

theorem reflectionBall_nonempty (n : ℕ) : (0 : Fin n → ℝ) ∈ reflectionBall n := by
  simp [reflectionBall,reflectionNormSq]

theorem reflectionBall_positive (n : ℕ) : 0 < volume (reflectionBall n) :=
  (reflectionBall_open n).measure_pos volume ⟨_,reflectionBall_nonempty n⟩

end MirrorPeriods.Sunset

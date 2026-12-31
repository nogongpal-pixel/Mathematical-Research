module

public import MirrorPeriods.SunsetExtra.ReflectionRotation
public import MirrorPeriods.SunsetExtra.ReflectionWeight

/-!
# One fundamental domain and the sine coordinates on its cap
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter Set Real
open scoped Topology

def reflectionCube (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun _ => Ioc (-1/2) (1/2)

def reflectionLift {n : ℕ} (x : Fin n → ℝ) : Angles n := fun i => (x i : Phase)

def reflectionSine {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => sin (π * x i)

def reflectionC {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  1 - 2 * reflectionNormSq (reflectionSine x) / n

def reflectionCap (n : ℕ) (a : ℝ) : Set (Fin n → ℝ) :=
  reflectionCube n ∩ {x | a < reflectionC x}

def reflectionChart {n : ℕ} (h : ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => arcsin (h*y i) / π

variable {n : ℕ} {a h δ : ℝ} {x y : Fin n → ℝ}

theorem reflectionCube_measurable (n : ℕ) : MeasurableSet (reflectionCube n) :=
  MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioc)

theorem reflectionLift_preserves (n : ℕ) :
    MeasurePreserving (reflectionLift (n := n)) (volume.restrict (reflectionCube n)) (torus n) := by
  have ht := UnitAddCircle.measurePreserving_mk (-1/2)
  rw [show (-1:ℝ)/2+1 = 1/2 by norm_num,angular_volume] at ht
  rw [volume_pi,reflectionCube,Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ : Fin n => volume.restrict (Ioc (-1/2:ℝ) (1/2)))
    (fun _ => angular) (fun _ => ht)

@[fun_prop] theorem reflectionSine_continuous : Continuous (reflectionSine (n := n)) := by
  unfold reflectionSine
  fun_prop

@[fun_prop] theorem reflectionC_continuous : Continuous (reflectionC (n := n)) := by
  unfold reflectionC
  fun_prop

theorem reflectionCap_measurable (n : ℕ) (a : ℝ) : MeasurableSet (reflectionCap n a) :=
  (reflectionCube_measurable n).inter (measurableSet_lt measurable_const reflectionC_continuous.measurable)

theorem reflect_cos (t : ℝ) : cos (2 * π * t) = 1 - 2 * sin (π*t)^2 := by
  rw [mul_assoc,cos_two_mul']
  linear_combination sin_sq_add_cos_sq (π*t)

theorem reflectionMean_lift (hn : 0 < n) (x : Fin n → ℝ) :
    (reflectionMean (reflectionLift x)).re = reflectionC x := by
  rw [reflectionMean,walk,← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  simp only [reflectionLift,phase_re,reflect_cos,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,← Finset.mul_sum]
  rw [sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]; rfl

theorem reflectionTail_cube (hn : 0 < n) (ha : 0 < a) :
    reflectionTail n (a^2) = 2 * ∫ x in reflectionCap n a, capWeight a (reflectionC x) := by
  rw [reflectionTail_cap n ha]
  have hf : Measurable (fun x : Angles n => capWeight a (reflectionMean x).re) := by
    fun_prop
  have he := (reflectionLift_preserves n).map_eq
  rw [← he,integral_map (reflectionLift_preserves n).measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [reflectionMean_lift hn]
  congr 1
  apply cap_restrict (reflectionCap_measurable n a) (reflectionCube_measurable n)
    inter_subset_left
  intro x hx h
  exact capWeight_vanish (le_of_not_gt (fun he => h ⟨hx,he⟩))

theorem reflectionChart_coord (hh : 0 < h) (hh' : h ≤ 1)
    (hy : y ∈ reflectionBall n) (i : Fin n) : |h * y i| < 1 := by
  rw [abs_mul,abs_of_pos hh]
  exact (mul_le_of_le_one_left (abs_nonneg _) hh').trans_lt (reflectionBall_coord hy i)

theorem reflectionChart_cube (hh : 0 < h) (hh' : h ≤ 1)
    (hy : y ∈ reflectionBall n) : reflectionChart h y ∈ reflectionCube n := by
  intro i _
  obtain ⟨hl,hu⟩ := abs_lt.mp (reflectionChart_coord hh hh' hy i)
  change -1/2 < arcsin (h*y i)/π ∧ arcsin (h*y i)/π ≤ 1/2
  rw [lt_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith only [neg_pi_div_two_lt_arcsin.mpr hl,arcsin_lt_pi_div_two.mpr hu]

theorem reflectionSine_chart (hh : 0 < h) (hh' : h ≤ 1)
    (hy : y ∈ reflectionBall n) :
    reflectionSine (reflectionChart h y) = fun i => h * y i := by
  funext i
  have hi := abs_lt.mp (reflectionChart_coord hh hh' hy i)
  simp only [reflectionSine,reflectionChart,mul_div_cancel₀ _ pi_pos.ne',
    sin_arcsin hi.1.le hi.2.le]

theorem reflectionChart_inj (hh : 0 < h) (hh' : h ≤ 1) :
    InjOn (reflectionChart (n := n) h) (reflectionBall n) := by
  intro y hy z hz he
  have hf := congrArg reflectionSine he
  rw [reflectionSine_chart hh hh' hy,reflectionSine_chart hh hh' hz] at hf
  exact funext fun i => mul_left_cancel₀ hh.ne' (congrFun hf i)

theorem reflectionNormSq_mul (h : ℝ) (y : Fin n → ℝ) :
    reflectionNormSq (fun i => h * y i) = h^2 * reflectionNormSq y := by
  simp only [reflectionNormSq,mul_pow,Finset.mul_sum]

theorem reflectionC_chart (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1)
    (hδ : 2*h^2 = (n:ℝ)*δ) (hy : y ∈ reflectionBall n) :
    reflectionC (reflectionChart h y) = 1 - δ * reflectionNormSq y := by
  rw [reflectionC,reflectionSine_chart hh hh' hy,reflectionNormSq_mul,← mul_assoc,hδ]
  rw [mul_assoc,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem reflectionChart_cap (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1)
    (hδ : 2*h^2 = (n:ℝ)*δ) (hp : 0 < δ) (hy : y ∈ reflectionBall n) :
    reflectionChart h y ∈ reflectionCap n (1-δ) := by
  refine ⟨reflectionChart_cube hh hh' hy,?_⟩
  change 1 - δ < reflectionC _
  rw [reflectionC_chart hn hh hh' hδ hy]
  exact sub_lt_sub_left (mul_lt_of_lt_one_right hp hy) _

theorem reflectionChart_of_cube (hh : 0 < h) (hx : x ∈ reflectionCube n) :
    reflectionChart h (fun i => h⁻¹ * reflectionSine x i) = x := by
  funext i
  have hi := hx i (mem_univ i)
  change -1/2 < x i ∧ x i ≤ 1/2 at hi
  have hl : -(π/2) ≤ π*x i := by
    linarith only [mul_le_mul_of_nonneg_left hi.1.le pi_pos.le]
  have hu : π*x i ≤ π/2 := by
    linarith only [mul_le_mul_of_nonneg_left hi.2 pi_pos.le]
  simp only [reflectionChart,reflectionSine,mul_inv_cancel_left₀ hh.ne',
    arcsin_sin hl hu,mul_div_cancel_left₀ _ pi_pos.ne']

theorem reflectionChart_surj (hn : 0 < n) (hh : 0 < h) (hδ : 2*h^2 = (n:ℝ)*δ) :
    SurjOn (reflectionChart (n := n) h) (reflectionBall n) (reflectionCap n (1-δ)) := by
  intro x hx
  refine ⟨_,?_,reflectionChart_of_cube hh hx.1⟩
  have he : 1-δ < 1-2*reflectionNormSq (reflectionSine x)/(n:ℝ) := hx.2
  change reflectionNormSq _ < 1
  rw [reflectionNormSq_mul,inv_pow,inv_mul_lt_iff₀ (pow_pos hh _),mul_one]
  rw [sub_lt_sub_iff_left,div_lt_iff₀ (by positivity : (0:ℝ) < n)] at he
  linarith only [hδ,he]

theorem reflectionChart_image (hn : 0 < n) (hh : 0 < h) (hh' : h ≤ 1)
    (hδ : 2*h^2 = (n:ℝ)*δ) (hp : 0 < δ) :
    reflectionChart h '' reflectionBall n = reflectionCap n (1-δ) :=
  Subset.antisymm
    (image_subset_iff.mpr (fun _ => reflectionChart_cap hn hh hh' hδ hp))
    (reflectionChart_surj hn hh hδ)

end MirrorPeriods.Sunset

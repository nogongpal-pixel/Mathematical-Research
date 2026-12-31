module

public import MirrorPeriods.MomentsExtra.LogDensity
public import MirrorPeriods.MomentsExtra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# An integral form of the Cauchy–Binet identity for moments on (0,1)
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open MeasureTheory Matrix


def volV : Measure V := volume.comap (Subtype.val : V → ℝ)

instance : IsFiniteMeasure volV where
  measure_univ_lt_top := by
    rw [volV, comap_subtype_coe_apply measurableSet_Ioo volume, Set.image_univ,
      Subtype.range_coe]
    simp

instance : volV.IsOpenPosMeasure :=
  Measure.IsOpenPosMeasure.comap _ isOpen_Ioo.isOpenEmbedding_subtypeVal

abbrev boxV (n : ℕ) : Measure (Fin n → V) :=
  Measure.pi (fun _ : Fin n => volV)

structure PositiveWeight (g : ℝ → ℝ) : Prop where
  int : IntegrableOn g V
  cont : ContinuousOn g V
  pos : ∀ u ∈ V, 0 < g u

def weightPow (g : ℝ → ℝ) (m : ℕ) (u : V) := g u * (u:ℝ)^m

variable {n : ℕ} {g : ℝ → ℝ}

theorem PositiveWeight.weightPow_int (hg : PositiveWeight g) (m : ℕ) :
    Integrable (weightPow g m) volV := by
  have hi : Integrable (fun u : V => g u) volV :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioo).mp hg.int
  refine hi.mul_bdd (c := 1)
    (continuous_subtype_val.pow m).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_pow, Real.norm_of_nonneg u.2.1.le]
  exact pow_le_one₀ u.2.1.le u.2.2.le

theorem weightPow_integral (g : ℝ → ℝ) (m : ℕ) :
    (∫ u, weightPow g m u ∂volV) = ∫ u in V, g u * u^m :=
  integral_subtype measurableSet_Ioo (fun u => g u * u^m)

def productWeight (g : ℝ → ℝ) (e : Fin n → ℕ) (x : Fin n → V) :=
  ∏ i, weightPow g (e i) (x i)

def nodes (x : Fin n → V) (i : Fin n) : ℝ := x i

def halfKernel (g : ℝ → ℝ) (e f : Fin n → ℕ) (x : Fin n → V) :=
  (genV e (nodes x)).det * productWeight g f x

def jointKernel (g : ℝ → ℝ) (e f : Fin n → ℕ) (x : Fin n → V) :=
  (genV e (nodes x)).det * (genV f (nodes x)).det * ∏ i, g (x i)

def momentMatrix (g : ℝ → ℝ) (e f : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => ∫ u in V, g u * u^(e i + f j))

variable (e f : Fin n → ℕ)

theorem PositiveWeight.product_int (hg : PositiveWeight g) :
    Integrable (productWeight g e) (boxV n) :=
  Integrable.fintype_prod (f := fun i => weightPow g (e i)) (fun _ => hg.weightPow_int _)

theorem product_integral (g : ℝ → ℝ) :
    (∫ x, productWeight g e x ∂boxV n) = ∏ i, ∫ u in V, g u * u^(e i) := by
  unfold productWeight boxV
  rw [integral_fintype_prod_eq_prod (fun i => weightPow g (e i))]
  simp_rw [weightPow_integral]

theorem halfKernel_sum (g : ℝ → ℝ) (x : Fin n → V) :
    halfKernel g e f x = ∑ σ : Equiv.Perm (Fin n),
      permSign σ * productWeight g (fun i => e (σ i) + f i) x := by
  rw [halfKernel, genV_sum, Finset.sum_mul]
  refine sum_congr rfl (fun σ _ => ?_)
  rw [mul_assoc, productWeight, productWeight, ← Finset.prod_mul_distrib]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [weightPow, weightPow, nodes, pow_add, mul_left_comm]

theorem PositiveWeight.half_int (hg : PositiveWeight g) :
    Integrable (halfKernel g e f) (boxV n) := by
  rw [funext (halfKernel_sum e f g)]
  exact integrable_finsetSum _ (fun _ _ => (hg.product_int _).const_mul _)

theorem PositiveWeight.half_integral (hg : PositiveWeight g) :
    (∫ x, halfKernel g e f x ∂boxV n) = (momentMatrix g e f).det := by
  simp only [halfKernel_sum, integral_finsetSum _ (fun _ _ => (hg.product_int _).const_mul _),
    integral_const_mul, product_integral]
  exact (Matrix.det_apply' (momentMatrix g e f)).symm

theorem jointKernel_sum (g : ℝ → ℝ) (x : Fin n → V) :
    jointKernel g e f x = ∑ σ : Equiv.Perm (Fin n), permSign σ * halfKernel g e (f ∘ σ) x := by
  rw [jointKernel, genV_sum f, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl (fun σ _ => ?_)
  simp only [halfKernel, productWeight, weightPow, nodes, Function.comp_apply, Finset.prod_mul_distrib]
  ring

theorem PositiveWeight.joint_int (hg : PositiveWeight g) :
    Integrable (jointKernel g e f) (boxV n) := by
  rw [funext (jointKernel_sum e f g)]
  exact integrable_finsetSum _ (fun _ _ => (hg.half_int _ _).const_mul _)

theorem moment_permute (g : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) :
    (momentMatrix g e (f ∘ σ)).det = permSign σ * (momentMatrix g e f).det :=
  Matrix.det_permute' σ (momentMatrix g e f)

/-- Andréief's identity, integrated over the whole cube. -/
theorem PositiveWeight.andreief (hg : PositiveWeight g) :
    (∫ x, jointKernel g e f x ∂boxV n) = n.factorial * (momentMatrix g e f).det := by
  simp only [jointKernel_sum, integral_finsetSum _ (fun _ _ => (hg.half_int _ _).const_mul _),
    integral_const_mul, hg.half_integral, moment_permute, ← mul_assoc, permSign_mul_self, one_mul]
  simp [Fintype.card_perm]

theorem PositiveWeight.joint_cont (hg : PositiveWeight g) :
    Continuous (jointKernel g e f) := by
  have hn : Continuous (nodes (n := n)) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hc : Continuous (fun u : V => g u) := continuousOn_iff_continuous_domRestrict.mp hg.cont
  refine ((genV_cont e).comp hn).mul ((genV_cont f).comp hn) |>.mul ?_
  exact continuous_finsetProd _ fun i _ => hc.comp (continuous_apply i)

def interiorGrid (i : Fin n) : V :=
  ⟨(i.val + (1:ℝ)) / (n+1), by
    constructor
    · positivity
    rw [div_lt_one (by positivity)]
    exact add_lt_add_left (Nat.cast_lt.mpr i.isLt) _⟩

theorem grid_mono : StrictMono (nodes (interiorGrid (n := n))) := by
  intro i j hij
  simp only [nodes, interiorGrid]
  exact div_lt_div_of_pos_right (by gcongr; exact hij) (by positivity)

theorem PositiveWeight.det_pos (hg : PositiveWeight g) (he : StrictMono e) (hf : StrictMono f) :
    0 < (momentMatrix g e f).det := by
  have hn : 0 ≤ jointKernel g e f := by
    intro x
    exact mul_nonneg (genV_product_nonneg he hf (x := nodes x) (fun i => (x i).2.1))
      (prod_nonneg fun i _ => (hg.pos _ (x i).2).le)
  have hp : 0 < jointKernel g e f interiorGrid := by
    have hgrid (i : Fin n) : 0 < nodes interiorGrid i := (interiorGrid i).2.1
    exact mul_pos (mul_pos (genV_pos he grid_mono hgrid) (genV_pos hf grid_mono hgrid))
      (prod_pos fun i _ => hg.pos _ (interiorGrid i).2)
  have hi := integral_pos_of_integrable_nonneg_nonzero (hg.joint_cont e f)
    (hg.joint_int e f) hn hp.ne'
  rw [hg.andreief] at hi
  exact pos_of_mul_pos_right hi (by positivity)

end MirrorPeriods.Moments

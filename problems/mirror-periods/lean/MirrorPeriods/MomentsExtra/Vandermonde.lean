module

public import MirrorPeriods.MomentsExtra.Sparse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Generalized Vandermonde positivity by interpolation to geometric nodes
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset Filter
open scoped Topology
open Matrix


variable {n : ℕ} {e f : Fin n → ℕ} {x y : Fin n → ℝ}

def genV (e : Fin n → ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => x j ^ e i

theorem genV_ne (he : StrictMono e) (hx : StrictMono x) (hp : ∀ i, 0 < x i) :
    (genV e x).det ≠ 0 := by
  rw [← det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit]
  intro a b h
  have hz := sub_eq_zero.mpr h
  rw [← Matrix.mulVec_sub] at hz
  refine sub_eq_zero.mp (sparse_zero he hx hp (fun i => ?_))
  exact congrFun hz i

theorem genV_cont (e : Fin n → ℕ) : Continuous (fun x => (genV e x).det) := by
  apply Continuous.matrix_det
  refine continuous_matrix (fun i j => ?_)
  exact (continuous_apply j).pow _

def geoNode (i : Fin n) : ℝ := 2 ^ i.val

theorem geoNode_mono : StrictMono (geoNode (n := n)) :=
  fun _ _ h => pow_lt_pow_right₀ one_lt_two h

theorem genV_geo (he : StrictMono e) : 0 < (genV e geoNode).det := by
  have hv : genV e geoNode = Matrix.vandermonde (fun i => (2:ℝ)^e i) := by
    ext i j
    rw [genV, Matrix.of_apply, geoNode, Matrix.vandermonde_apply, ← pow_mul,
      ← pow_mul, mul_comm j.val]
  rw [hv, Matrix.det_vandermonde]
  refine prod_pos (fun i _ => prod_pos (fun j hj => sub_pos.mpr ?_))
  exact pow_lt_pow_right₀ one_lt_two (he (mem_Ioi.mp hj))

private theorem blend_lt {t a b c d : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : a < c) (hb : b < d) : (1-t)*a + t*b < (1-t)*c + t*d := by
  rcases ht.1.eq_or_lt with h | h
  · simpa [← h] using ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht.2))
    (mul_lt_mul_of_pos_left hb h)

/-- Ordered positive nodes can be interpolated to geometric nodes without
passing through a singular matrix. There the ordinary Vandermonde product
fixes the orientation. -/
theorem genV_pos (he : StrictMono e) (hx : StrictMono x) (hp : ∀ i, 0 < x i) :
    0 < (genV e x).det := by
  let p (t : ℝ) (i : Fin n) := (1-t)*x i + t*geoNode i
  have hc : Continuous p := by unfold p; fun_prop
  have h0 : p 0 = x := by ext i; simp [p]
  have h1 : p 1 = geoNode := by ext i; simp [p]
  by_contra! hn
  have hmem : 0 ∈ Set.Icc (genV e (p 0)).det (genV e (p 1)).det := by
    rw [h0,h1]; exact ⟨hn, (genV_geo he).le⟩
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one
    ((genV_cont e).comp hc).continuousOn hmem
  have hm : StrictMono (p t) := fun i j hij => blend_lt ht (hx hij) (geoNode_mono hij)
  have hp' (i : Fin n) : 0 < p t i := by
    have hg : 0 < geoNode i := pow_pos zero_lt_two _
    simpa [p] using blend_lt ht (hp i) hg
  exact genV_ne he hm hp' hz

def permSign (σ : Equiv.Perm (Fin n)) : ℝ := (Equiv.Perm.sign σ : ℤ)

@[simp] theorem permSign_mul_self (σ : Equiv.Perm (Fin n)) : permSign σ * permSign σ = 1 := by
  rw [permSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

theorem genV_permute (e : Fin n → ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (genV e (x ∘ σ)).det = permSign σ * (genV e x).det :=
  Matrix.det_permute' σ (genV e x)

theorem genV_product_nonneg (he : StrictMono e) (hf : StrictMono f) (hp : ∀ i, 0 < x i) :
    0 ≤ (genV e x).det * (genV f x).det := by
  by_cases hj : Function.Injective x
  · have hmono := (Tuple.monotone_sort x).strictMono_of_injective
      (hj.comp (Tuple.sort x).injective)
    have hpos (i : Fin n) : 0 < (x ∘ Tuple.sort x) i := hp _
    have h := mul_pos (genV_pos he hmono hpos) (genV_pos hf hmono hpos)
    rw [genV_permute, genV_permute, mul_mul_mul_comm, permSign_mul_self, one_mul] at h
    exact h.le
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hj
  have hz : (genV e x).det = 0 := Matrix.det_zero_of_column_eq hne
    (fun k => congrArg (fun t => t^e k) hij)
  rw [hz, zero_mul]

theorem genV_sum (e : Fin n → ℕ) (x : Fin n → ℝ) :
    (genV e x).det = ∑ σ : Equiv.Perm (Fin n), permSign σ * ∏ i, x i ^ e (σ i) :=
  Matrix.det_apply' (genV e x)

end MirrorPeriods.Moments

module

public import MirrorPeriods.Moments.Signs

/-!
# Orthogonal expansion of monotone Lipschitz observables
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Moments

open Finset PowerSeries Filter
open scoped Topology
open scoped Matrix


def projection (p : ℕ → ℝ) (n : ℕ) (f g : ℕ → ℝ) :=
  dot p n g f / dot p n g g

variable {p f u : ℕ → ℝ} {q z : ℝ} {n j : ℕ}

theorem Poles.expansion (hp : Ratios p) (hu : Poles p n q u) (f : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) :
    f i = projection p n f 1 +
      ∑ j ∈ range n, kernel q (u j) i * projection p n f (kernel q (u j)) := by
  have h := congrArg (fun A => (A *ᵥ sample n f) ⟨i, Nat.lt_succ_of_le hi⟩)
    (hu.orthogonal hp).inverse
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  change (∑ j : Fin (n+1), modes q u j i * (dual p n (modes q u) *ᵥ sample n f) j) = f i at h
  have hh : f i = ∑ j ∈ range (n+1), modes q u j i * projection p n f (modes q u j) :=
    by simpa only [project, ← Fin.sum_univ_eq_sum_range, projection] using h.symm
  simpa only [sum_range_succ', modes, Pi.one_apply, one_mul, add_comm (projection p n f 1)]
    using hh

theorem projection_nonneg (hp : Ratios p) (hz : Gap q z j)
    (he : dot p n (kernel q z) 1 = 0) (hf : Monotone f) :
    0 ≤ projection p n f (kernel q z) := by
  refine div_nonneg ?_ (dot_pos hp
    (fun i => div_ne_zero hz.pos.ne' (sub_ne_zero.mpr (hz.ne i))) n).le
  have hc : dot p n (kernel q z) f = dot p n (kernel q z) (fun i => f i - f j) := by
    simp only [dot, Pi.one_apply, mul_one] at he
    simp only [dot, mul_sub, sum_sub_distrib, ← sum_mul, he, zero_mul, sub_zero]
  rw [hc]
  refine sum_nonneg fun i _ => ?_
  rw [mul_assoc]
  refine mul_nonneg (hp.pos i).le ?_
  rcases le_or_gt i j with hi | hi
  · exact mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos hz.pos.le (sub_nonpos.mpr
        (hz.hi.le.trans (pow_le_pow_of_le_one hz.grid.pos.le hz.grid.lt.le hi))))
      (sub_nonpos.mpr (hf hi))
  exact mul_nonneg (div_nonneg hz.pos.le (sub_nonneg.mpr
    ((pow_le_pow_of_le_one hz.grid.pos.le hz.grid.lt.le hi).trans hz.lo.le)))
    (sub_nonneg.mpr (hf hi.le))

theorem projection_bounds (hp : Ratios p) (hz : Gap q z j)
    (he : dot p n (kernel q z) 1 = 0) (hj : j < n)
    (hf : ∀ i, f i ≤ f (i+1) ∧ f (i+1) - f i ≤ 1-q) :
    0 ≤ projection p n f (kernel q z) ∧ projection p n f (kernel q z) ≤ 1-q := by
  refine ⟨projection_nonneg hp hz he (monotone_nat_of_le_succ fun i => (hf i).1), ?_⟩
  have hm : Monotone fun i => (1-q) * height i - f i := by
    refine monotone_nat_of_le_succ fun i => ?_
    simp only [height, Nat.cast_succ, mul_add, mul_one]
    linarith only [(hf i).2]
  have ht := projection_nonneg hp hz he hm
  have hs : dot p n (kernel q z) (fun i => (1-q) * height i - f i) =
      (1-q) * dot p n (kernel q z) height - dot p n (kernel q z) f := by
    simp only [dot, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]
  rw [projection, hs, sub_div, mul_div_assoc] at ht
  exact (le_of_sub_nonneg ht).trans (mul_le_of_le_one_right hz.grid.sub.le
    (slope_bounds hp hz hj he).2)

/-! The substitution variable is `c * (X - 1)`. Applied at each rational fraction
separately it needs no formal substitution with nonzero constant term. -/

def node (c t : ℝ) := c*t / (1+c*t)
def damp (c t : ℝ) := 1 / (1+c*t)

def affineDen (c t : ℝ) : PS := 1 + C (c*t) * (1-X)
def affineGeo (c t : ℝ) : PS := C (damp c t) * geo (node c t)

variable {c t : ℝ}

theorem affine_inverse (hc : 0 < c) (ht : 0 < t) :
    affineDen c t * affineGeo c t = 1 := by
  have hm : affineDen c t * C (damp c t) = line (node c t) := by
    have hh : C (damp c t) + C (c*t) * C (damp c t) = (1 : PS) := by
      rw [← map_mul, ← map_add, ← C.map_one]
      congr 1
      rw [← one_add_mul, damp, mul_one_div, div_self (by positivity)]
    rw [affineDen, line, show node c t = c*t*damp c t by simp [node, damp, div_eq_mul_inv],
      map_mul C (c*t) (damp c t)]
    linear_combination hh
  rw [affineGeo, ← mul_assoc, hm, line_geo]

theorem affine_kernel (hc : 0 < c) (hz : Gap q z j) (i : ℕ) :
    C (kernel q z i) * affineGeo c (q^i) =
    C (kernel q z i) * affineGeo c z + (1 - affineGeo c z) * affineGeo c (q^i) := by
  have h : C (kernel q z i) * (affineDen c z - affineDen c (q^i)) = affineDen c z - 1 := by
    have hk : kernel q z i * (c*z-c*q^i) = c*z := by
      rw [kernel, ← mul_sub]
      field_simp [sub_ne_zero.mpr (hz.ne i)]
    rw [affineDen, affineDen, add_sub_add_left_eq_sub, ← sub_mul, ← mul_assoc, ← map_sub,
      ← map_mul, hk, add_sub_cancel_left]
  have hh := congrArg (fun y => y * affineGeo c z * affineGeo c (q^i)) h
  have hz' := affine_inverse hc hz.pos
  have hi := affine_inverse hc (pow_pos hz.grid.pos i)
  linear_combination hh - C (kernel q z i) * affineGeo c (q^i) * hz' +
    C (kernel q z i) * affineGeo c z * hi + affineGeo c (q^i) * hz'

def affineTransform (c q : ℝ) (p : ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) : PS :=
  ∑ i ∈ range (n+1), C (p i * f i) * affineGeo c (q^i)

theorem affine_coeff (c q : ℝ) (p : ℕ → ℝ) (n : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    coeff m (affineTransform c q p n f) =
      ∑ i ∈ range (n+1), p i * f i * (damp c (q^i) * node c (q^i)^m) := by
  simp only [affineTransform, map_sum, affineGeo, coeff_C_mul, coeff_geo]

theorem affine_const_pos (hc : 0 < c) (hq : Inside q) (hp : Ratios p) (n : ℕ) :
    0 < constantCoeff (affineTransform c q p n 1) := by
  rw [← coeff_zero_eq_constantCoeff_apply, affine_coeff]
  refine sum_pos (fun i _ => ?_) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  simp only [Pi.one_apply, mul_one, pow_zero, damp]
  have hi := hp.pos i
  have hq' := hq.pos
  positivity

theorem affine_transform_kernel (hc : 0 < c) (hz : Gap q z j)
    (he : dot p n (kernel q z) 1 = 0) :
    affineTransform c q p n (kernel q z) =
      (1 - affineGeo c z) * affineTransform c q p n 1 := by
  simp only [dot, Pi.one_apply, mul_one] at he
  simp only [affineTransform, map_mul, mul_assoc, affine_kernel hc hz, mul_add,
    sum_add_distrib, Pi.one_apply, mul_one]
  simp_rw [← mul_assoc, ← map_mul]
  rw [← sum_mul, ← map_sum, he, map_zero, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem Poles.affine_decompose (hp : Ratios p) (hu : Poles p n q u) (c : ℝ) (f : ℕ → ℝ) :
    affineTransform c q p n f = C (projection p n f 1) * affineTransform c q p n 1 +
      ∑ j ∈ range n, C (projection p n f (kernel q (u j))) *
        affineTransform c q p n (kernel q (u j)) := by
  simp only [affineTransform, Pi.one_apply, mul_one, mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [hu.expansion hp f (Nat.le_of_lt_succ (mem_range.mp hi)), mul_add, map_add,
    add_mul, mul_sum, map_sum, sum_mul]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun j _ => ?_)
  all_goals simp only [map_mul, mul_left_comm, mul_comm, mul_assoc]

theorem Poles.affine_div (hp : Ratios p) (hu : Poles p n q u) (hq : Inside q)
    (hc : 0 < c) (f : ℕ → ℝ) :
    affineTransform c q p n f * (affineTransform c q p n 1)⁻¹ =
      C (projection p n f 1) +
        ∑ j ∈ range n, C (projection p n f (kernel q (u j))) *
          (1 - affineGeo c (u j)) := by
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (affine_const_pos hc hq hp n).ne',
    hu.affine_decompose hp c f, add_mul, sum_mul]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j hj => ?_)
  rw [affine_transform_kernel hc (hu.gap j (mem_range.mp hj)) (hu.zero j (mem_range.mp hj)),
    mul_assoc]

end MirrorPeriods.Moments

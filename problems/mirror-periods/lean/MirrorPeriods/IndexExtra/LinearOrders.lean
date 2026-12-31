module

public import MirrorPeriods.IndexExtra.Generators
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Orders of the linear generators and projective scaling
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

theorem loopGen_order (hn : 2 ≤ n) (a : ℤ) :
    loopGen n ^ a = 1 ↔ loopDegree n * mPrime n ∣ a := by
  rw [← zeta_zpow_iff (mul_pos (degree_pos n) (defect_bound n hn).1).ne']
  constructor
  · intro h
    rw [← loopGen_first, ← coe_body_zpow, h]; rfl
  intro h
  apply diag_ext
  · simp [square_loop]
  rw [coe_body_zpow, loopGen_first, h]
  rfl

theorem signGen_order (n : ℕ) (a : ℤ) : signGen n ^ a = 1 ↔ multiplier n ∣ a := by
  rw [← zeta_zpow_iff (multiplier_pos n).ne']
  constructor
  · intro h
    rw [← square_sign, ← coe_square_zpow, h]; rfl
  intro h
  apply diag_ext
  · rw [coe_square_zpow, square_sign, h]; rfl
  rw [coe_body_zpow, body_sign, one_zpow]; rfl

theorem gradeGen_order (n : ℕ) (a : ℤ) : gradeGen n ^ a = 1 ↔ loopDegree n ∣ a := by
  rw [← zeta_zpow_iff (degree_pos n).ne']
  constructor
  · intro h
    rw [← gradeGen_last, ← coe_body_zpow, h]; rfl
  intro h
  apply diag_ext
  · change (zeta (loopDegree n) ^ U n) ^ a = 1
    rw [← zpow_mul, zpow_mul', h, one_zpow]
  change (zeta (loopDegree n) ^ weightAt (firstSlot n)) ^ a = 1
  rw [← zpow_mul, zpow_mul', h, one_zpow]

/-- Weighted scaling on the actual coordinates. The odd-dimensional case
has no isolated coordinate. -/
def IsScaling (g : Diagonal n) : Prop :=
  ∃ z : ℂˣ, (n%2 ≠ 1 → g.val.1 = z^U n) ∧ ∀ i, g.val.2 i = z^weightAt i

theorem scaling_root {g : Diagonal n} {z : ℂˣ} (h : ∀ i, g.val.2 i = z^weightAt i) :
    z^loopDegree n = 1 := by
  have hg : Preserves g.val := g.property
  rw [← weight_equation (firstSlot n), zpow_add, zpow_mul', ← h, ← h]
  exact hg.2 _

theorem no_square (hn : n%2 = 1) (g : Diagonal n) : g.val.1 = 1 := by
  have hg : Preserves g.val := g.property
  have hη : multiplier n = 1 := by simp [multiplier,row,hn,odd]
  simpa only [hη, zpow_one] using hg.1

theorem scaling_iff (g : Diagonal n) :
    IsScaling g ↔ g ∈ Subgroup.zpowers (gradeGen n) := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨z,hz,ht⟩
    obtain ⟨r,rfl⟩ := zeta_surjective (degree_pos n).ne' (scaling_root ht)
    refine ⟨r,diag_ext ?_ ?_⟩
    · by_cases hn : n%2 = 1
      · exact (no_square hn _).trans (no_square hn _).symm
      rw [hz hn]
      change (zeta (loopDegree n) ^ U n) ^ r = _
      rw [← zpow_mul, zpow_mul']
    rw [ht]
    change (zeta (loopDegree n) ^ weightAt (firstSlot n)) ^ r = _
    rw [← zpow_mul, zpow_mul']
  rintro ⟨r,rfl⟩
  refine ⟨zeta (loopDegree n)^r,fun _ => ?_,fun i => ?_⟩
  · change (zeta (loopDegree n) ^ U n) ^ r = _
    rw [← zpow_mul, zpow_mul']
  change (zeta (loopDegree n) ^ weightAt i) ^ r = _
  rw [← zpow_mul, zpow_mul']

def beforeLast (n : ℕ) := (data n).P * (row n).den * bPrime n

theorem inverse_weight (n : ℕ) :
    (loopDegree n-vPrime n)*beforeLast n =
      1+loopDegree n*(beforeLast n-mPrime n) := by
  unfold loopDegree beforeLast
  linear_combination -determinant n

theorem loopGen_power (hn : 2 ≤ n) :
    loopGen n ^ mPrime n = (gradeGen n / signGen n) ^ beforeLast n := by
  rw [grade_in_generators hn, mul_div_cancel_right, ← zpow_mul, mul_assoc, inverse_weight,
    mul_add, mul_one, zpow_add]
  have h : loopDegree n * mPrime n ∣
      mPrime n * (loopDegree n * (beforeLast n-mPrime n)) := by
    rw [← mul_assoc, mul_comm (mPrime n)]; exact dvd_mul_right _ _
  rw [(loopGen_order hn _).mpr h,mul_one]

/-- The odd order m is one modulo the parity multiplier (1 or 2). -/
theorem m_multiplier (n : ℕ) : mPrime n ≡ 1 [ZMOD multiplier n] := by
  rcases row_cases n with h | h <;> rw [multiplier, h]
  · exact Int.modEq_iff_dvd.mpr (one_dvd _)
  exact m_odd n

theorem m_bezout (n : ℕ) : ∃ r : ℤ, 1 = mPrime n + multiplier n * r := by
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp (m_multiplier n)
  exact ⟨r,by omega⟩

theorem cancel_multiplier {k : ℤ} (h : mPrime n ∣ multiplier n * k) : mPrime n ∣ k := by
  obtain ⟨r,hr⟩ := m_bezout n
  rw [show k = mPrime n*k + multiplier n*k*r by linear_combination k*hr]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)

theorem exact_order {G : Type} [Group G] {x : G} {d : ℤ} (hd : 0 ≤ d)
    (h : ∀ k : ℤ, x^k = 1 ↔ d ∣ k) : (orderOf x : ℤ) = d := by
  apply Int.dvd_antisymm (Int.natCast_nonneg _) hd
  · exact orderOf_dvd_iff_zpow_eq_one.mpr ((h d).mpr (dvd_refl _))
  exact (h _).mp (orderOf_dvd_iff_zpow_eq_one.mp (dvd_refl _))

end MirrorPeriods.Index

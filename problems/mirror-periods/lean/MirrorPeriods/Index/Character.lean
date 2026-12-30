module

public import MirrorPeriods.Index.Growth

/-!
# The order of the character furnished by the last mirror charge
-/

@[expose] public section
namespace MirrorPeriods.Index

def multiplier (n : ℕ) : ℤ := (row n).den - 1

theorem index_pos {n : ℕ} (hn : 2 ≤ n) : 0 < index n :=
  Int.ediv_pos_of_pos_of_dvd (defect_bound n hn).1 (Int.natCast_nonneg _) (Int.gcd_dvd_left _ _)

theorem gcd_cancel {m : ℤ} (hm : 0 < m) (e k : ℤ) :
    m ∣ k*e ↔ (m / (m.gcd e:ℤ)) ∣ k := by
  have hg := Int.gcd_dvd_left m e
  constructor
  · intro h
    apply Int.dvd_of_mul_dvd_mul_right
      (Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_left e hm.ne')).ne'
    rw [Int.ediv_mul_cancel hg, Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc k e]
    exact Int.dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left h _)
  rintro ⟨q,rfl⟩
  obtain ⟨t, ht⟩ := Int.gcd_dvd_right m e
  refine ⟨q*t, ?_⟩
  linear_combination (m/(m.gcd e:ℤ))*q*ht + q*t*Int.ediv_mul_cancel hg

theorem even_parity {n : ℕ} (hr : row n = even) : E n ≡ 1 [ZMOD 2] := by
  have h := integral n
  rw [hr] at h
  simp only [even, Int.ModEq] at h ⊢
  omega

theorem m_odd (n : ℕ) : mPrime n ≡ 1 [ZMOD 2] := by
  have hg : (data n).g ≡ 1 [ZMOD 2] := by
    refine (state_one (e := (row n).start) ?_ (count n)).back
    rcases row_cases n with h | h <;> rw [h] <;> decide
  rw [mPrime, Row.m, read_exponents]
  rcases row_cases n with hr | hr <;> rw [hr]
  · simp [odd, Int.ModEq, mul_assoc, Int.add_emod]
  have he := even_parity hr
  rw [E, read_exponents, hr] at he
  have hb : even.b (data n) ≡ 1 [ZMOD 2] := by
    simpa only [Row.b, add_zero, zero_mul] using he.add
      ((show even.delta ≡ 0 [ZMOD 2] by decide).mul_right (data n).t)
  exact ((((hb.mul_left even.den).mul hg).sub_right even.den).add_right 1).trans (by decide)

theorem double_dvd {e m k : ℤ} (he : e ≡ 1 [ZMOD 2]) (hm : 0 < m) :
    2*m ∣ k*e ↔ 2*(m / (m.gcd e:ℤ)) ∣ k := by
  by_cases h : 2 ∣ k
  · obtain ⟨i, rfl⟩ := h
    rw [mul_assoc, Int.mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0),
      Int.mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0), gcd_cancel hm]
  have h' : ¬ 2 ∣ k*e := fun ht => h (by simpa using (he.mul_left k).dvd_iff.mp ht)
  exact iff_of_false (fun ht => h' (dvd_of_mul_right_dvd ht))
    (fun ht => h (dvd_of_mul_right_dvd ht))

theorem character_order {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    multiplier n * mPrime n ∣ k * E n ↔ multiplier n * index n ∣ k := by
  have hp := (defect_bound n hn).1
  rcases row_cases n with hr | hr <;> rw [multiplier, hr]
  · change 1 * mPrime n ∣ _ ↔ (1:ℤ) * index n ∣ k
    simpa only [one_mul, index, defect] using gcd_cancel hp (E n) k
  exact double_dvd (even_parity hr) hp

theorem index_smaller {n : ℕ} (hn : 2 ≤ n) (h : defect n ≠ 1) :
    index n < mPrime n := by
  have hpos : 0 < defect n := Int.gcd_pos_of_ne_zero_left _ (defect_bound n hn).1.ne'
  rw [← index_mul]
  exact lt_mul_of_one_lt_right (index_pos hn) (by omega)

end MirrorPeriods.Index

import Four.W4LastBase

/-! # The three evaluations of the last term in the transformation -/
noncomputable section
namespace Four.WeightFour
open Finset Last
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] {i ζ : K}

set_option maxHeartbeats 5000000 in
theorem last_01 (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (jj (kk (kk (jj seed) + op (-1) (jj seed)))) ζ =
      (4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 2)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 2)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 1 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 1 2)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 3 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 3 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 0)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 1 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 3 0)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 3 2)) +
      i * (-4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 0 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 0 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 2 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 3 2 3)) := by
  have h := Last.one hp hi hζ 1
  simp only [pow_one] at h
  rw [h]
  simp only [Last.pair, Last.triple, sum_range_succ, sum_range_zero, zero_add]
  simp +decide only [Last.onePhase, first, middle, outer, phase hi, ↓reduceIte,
    sub_self, zero_mul, mul_zero, add_zero, zero_add]
  ring

private theorem zeta_zero (i : K) : Last.zetaPhase i 0 = 0 := by
  simp +decide only [Last.zetaPhase, first, Nat.cast_zero, sub_zero, mul_zero,
    ZMod.val_zero, pow_zero]
  ring

private theorem zeta_one (hi : i^2 = -1) : Last.zetaPhase i 1 = 2+2*i := by
  simp +decide only [Last.zetaPhase, first, phase hi, ↓reduceIte]
  linear_combination -hi

private theorem zeta_two (hi : i^2 = -1) : Last.zetaPhase i 2 = -2+2*i := by
  simp +decide only [Last.zetaPhase, first, phase hi, ↓reduceIte]
  ring

private theorem zeta_three (hi : i^2 = -1) : Last.zetaPhase i 3 = 0 := by
  simp +decide only [Last.zetaPhase, first, phase hi, ↓reduceIte]
  linear_combination hi

set_option maxHeartbeats 5000000 in
theorem last_10 (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (jj (kk (kk ((1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed) + op (-1) ((1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed)))) (1 : K) =
      (-4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 0)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 2)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 2 1)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 2 3)) +
      i * (-4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 2)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 2)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 0)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 2 1)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 2 3)) := by
  have h := Last.zeta hp hi hζ 0
  simp only [pow_zero] at h
  rw [h]
  simp only [Last.pair, Last.triple, sum_range_succ, sum_range_zero, zero_add]
  simp only [zeta_zero, zeta_one hi, zeta_two hi, zeta_three hi, zero_mul, add_zero, zero_add]
  simp +decide only [middle, outer, phase hi, ↓reduceIte,
    sub_self, mul_zero, zero_add]
  ring

set_option maxHeartbeats 5000000 in
theorem last_11 (hp : 5 < p) (hi : i^2 = -1) (hζ : ∀ n : ℕ, ζ^n = i^(rho p n).val) :
    pt p (jj (kk (kk ((1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed) + op (-1) ((1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed)))) ζ =
      (4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 2)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 1)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 0)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 1 2)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 2 1)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 2 3)) +
      i * (-4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 1 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 3)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 0)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 3 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 1 2)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 1)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 3)
        - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 0)
        + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 3 2)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 1 0)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 1 2)
        - 4 * algebraMap (ZMod p) K (H2 p 3 1 2 1)
        + 4 * algebraMap (ZMod p) K (H2 p 3 1 2 3)) := by
  have h := Last.zeta hp hi hζ 1
  simp only [pow_one] at h
  rw [h]
  simp only [Last.pair, Last.triple, sum_range_succ, sum_range_zero, zero_add]
  simp only [zeta_zero, zeta_one hi, zeta_two hi, zeta_three hi, zero_mul, add_zero, zero_add]
  simp +decide only [middle, outer, phase hi, ↓reduceIte,
    sub_self, mul_zero, zero_add]
  linear_combination
    (-4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 1)
      + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 0 3)
      - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 1)
      + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 1 2 3)
      + 4 * algebraMap (ZMod p) K (H2 p 3 1 2 1)
      - 4 * algebraMap (ZMod p) K (H2 p 3 1 2 3)
      + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 1)
      - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 0 3)
      + 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 1)
      - 4 * algebraMap (ZMod p) K (H3 p 1 2 1 2 2 3)) * hi

end Four.WeightFour
end

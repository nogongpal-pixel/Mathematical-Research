import Four.W4Star
import Four.W4Rec

/-! # The fourth-root case of the transformed logarithm -/

noncomputable section
namespace Four.WeightFour
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
private theorem past_sign {a : K} (ha : a ≠ 0) (hs : a^2 = 1)
    {n : ℕ} (hn : n < p) :
    wave (op a seed) n = a * lag seed n + lag (lag seed) n := by
  cases n with
  | zero => simp [lag]
  | succ k => exact wave_sign ha hs seed hn

private def correction (i ζ : K) : ℕ → K :=
  (1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed

omit [Fact p.Prime] in
private theorem correction_rec (i ζ : K) (hz : ζ^2 = -1) (hz0 : ζ ≠ 0)
    {n : ℕ} (hn : n+1 < p) :
    (ζ-1) * wave (correction i ζ) (n+1) + (ζ+1)*wave (correction i ζ) n =
      -2*(seed n - lag seed n) + 2*(seed n + lag seed n)*(ζ*i) := by
  simp only [correction, wave_add, wave_sub, wave_smul]
  rw [wave_sign one_ne_zero (one_pow _) seed hn,
      wave_sign (neg_ne_zero.mpr one_ne_zero) neg_one_sq seed hn,
      past_sign one_ne_zero (one_pow _) (Nat.lt_of_succ_lt hn),
      past_sign (neg_ne_zero.mpr one_ne_zero) neg_one_sq (Nat.lt_of_succ_lt hn)]
  linear_combination -(ζ+1)*(1-i) * wave_rec (neg_ne_zero.mpr hz0) seed hn
    - (1-i) * wave (op (-ζ) seed) (n+1) * hz

private theorem lag_tr_seed (hp : 5 < p) {n : ℕ} (hn : n < p) :
    lag (tr p (seed : ℕ → K)) n = lag seed n := by
  cases n with
  | zero => rfl
  | succ k => exact seed_tr hp k (Nat.lt_of_succ_lt hn)

private theorem wave_correct (hp : 5 < p) (i ζ : K) (hi : i^2 = -1) (hz : ζ^2 = -1)
    (hpi : ζ^p = -i) (n : ℕ) (hn : n < p) :
    wave (tr p (op ζ seed)) n = wave (correction i ζ) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz0 : ζ ≠ 0 := fun h => by simp [h] at hz
    have hz1 : ζ - 1 ≠ 0 := by
      intro e
      exact two_ne (K := K) hp (by linear_combination hz - (ζ+1)*e)
    have he : (-i)⁻¹ = i := inv_eq_of_mul_eq_one_right (by rw [neg_mul, ← pow_two, hi, neg_neg])
    have h := op_recurrence hp hz0 seed (Nat.lt_of_succ_lt hn)
    rw [ih (Nat.lt_of_succ_lt hn), seed_tr hp n (Nat.lt_of_succ_lt hn),
      lag_tr_seed hp (Nat.lt_of_succ_lt hn), hpi, div_eq_mul_inv, he, pt_seed hp, mul_one] at h
    exact mul_left_cancel₀ hz1
      (add_right_cancel (h.trans (correction_rec i ζ hz hz0 hn).symm))

/-- The transformed logarithm at a fourth root of unity. -/
theorem tr_z (hp : 5 < p) (i ζ : K) (hi : i^2 = -1) (hz : ζ^2 = -1) (hpi : ζ^p = -i) :
    Agree p (tr p (op ζ seed)) (pt p (op ζ seed) 1 • seed +
      ((1-i) • op (-ζ) seed + i • op 1 seed - op (-1) seed)) := by
  refine agree_of_wave ?_ (fun n hn => ?_)
  · simp [tr_zero hp, seed, op]
  rw [wave_add, wave_smul, wave_seed, mul_zero, zero_add, wave_correct hp i ζ hi hz hpi _ hn, correction]

end Four.WeightFour
end

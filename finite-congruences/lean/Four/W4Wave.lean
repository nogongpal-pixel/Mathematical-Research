import Four.W4Ops

/-! A coefficient calculus for the Möbius substitution. The sequence
`wave f` is the coefficient sequence of x(1−x²) f'(x). -/
noncomputable section
namespace Four.WeightFour
open Finset Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

def lag (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => f n

def vel (f : ℕ → K) (n : ℕ) := (n:K) * f n
def wave (f : ℕ → K) (n : ℕ) := vel f n - lag (lag (vel f)) n

@[simp] theorem wave_zero (f : ℕ → K) : wave f 0 = 0 := by simp [wave, vel, lag]

@[simp] theorem wave_add (f g : ℕ → K) (n : ℕ) :
    wave (f+g) n = wave f n + wave g n := by
  rcases n with _|_|n <;> simp [wave, vel, lag, mul_add]
  ring

@[simp] theorem wave_sub (f g : ℕ → K) (n : ℕ) :
    wave (f-g) n = wave f n - wave g n := by
  rcases n with _|_|n <;> simp [wave, vel, lag, mul_sub]
  ring

@[simp] theorem wave_smul (c : K) (f : ℕ → K) (n : ℕ) :
    wave (c • f) n = c * wave f n := by
  rcases n with _|_|n <;> simp [wave, vel, lag]
  ring

@[simp] theorem wave_seed (n : ℕ) : wave (seed : ℕ → K) n = 0 := by
  rcases n with _|_|_|_|n <;> simp [wave, vel, lag, seed]

omit [Fact p.Prime] in
theorem vel_op (a : K) (f : ℕ → K) {n : ℕ} (hn : n < p) :
    vel (op a f) n = (a^n)⁻¹ * (∑ j ∈ range n, f j * a^j) := by
  by_cases h : n = 0
  · simp [h, vel]
  exact mul_div_cancel₀ _ (Weight.castNZ (Nat.pos_of_ne_zero h) hn)

omit [Fact p.Prime] in
theorem vel_rec {a : K} (ha : a ≠ 0) (f : ℕ → K) {n : ℕ} (hn : n+1 < p) :
    a * vel (op a f) (n+1) - vel (op a f) n = f n := by
  rw [vel_op a f hn, vel_op a f (Nat.lt_of_succ_lt hn), sum_range_succ, pow_succ]
  field_simp
  ring

omit [Fact p.Prime] in
theorem wave_rec {a : K} (ha : a ≠ 0) (f : ℕ → K) {n : ℕ} (hn : n+1 < p) :
    a * wave (op a f) (n+1) - wave (op a f) n = f n - lag (lag f) n := by
  have h := vel_rec ha f hn
  rcases n with _|_|n
  · simpa [wave, lag, vel] using h
  · simpa [wave, lag, vel] using h
  simp only [wave, lag]
  linear_combination h - vel_rec ha f (by omega : n+1 < p)

omit [Fact p.Prime] in
theorem wave_sign {a : K} (ha : a ≠ 0) (hs : a^2 = 1) (f : ℕ → K)
    {n : ℕ} (hn : n+1 < p) : wave (op a f) (n+1) = a*f n + lag f n := by
  have h := vel_rec ha f hn
  cases n with
  | zero =>
    simp only [wave, lag]
    have hz : vel (op a f) 0 = 0 := by simp [vel]
    linear_combination a*h - vel (op a f) 1 * hs + a*hz
  | succ n =>
    simp only [wave, lag]
    linear_combination a*h + vel_rec ha f (Nat.lt_of_succ_lt hn) -
      vel (op a f) (n+1+1) * hs

omit [Fact p.Prime] in
theorem wave_kk (f : ℕ → K) (h0 : f 0 = 0) {n : ℕ} (hn : n+1 < p) :
    wave (kk f) (n+1) = f (n+1) - lag f n := by
  have hk (k : ℕ) (hk : k < p) : vel (kk f) k = f k := by
    by_cases h : k = 0
    · simp [h, h0, vel]
    exact mul_div_cancel₀ _ (Weight.castNZ (Nat.pos_of_ne_zero h) hk)
  cases n with
  | zero => simp only [wave, lag, hk _ hn]
  | succ n => simp only [wave, lag, hk _ hn, hk _ (by omega : n < p)]

omit [Fact p.Prime] in
theorem agree_of_wave {f g : ℕ → K} (h0 : f 0 = g 0)
    (h : ∀ n, n+1 < p → wave f (n+1) = wave g (n+1)) : Agree p f g := by
  have hv : ∀ k, k < p → vel f k = vel g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rcases k with _|_|n
      · simp [vel]
      · simpa [wave, lag] using h 0 hk
      · simpa only [wave, lag, ih n (by omega) (by omega), sub_left_inj] using h (n+1) hk
  intro n hn
  by_cases he : n = 0
  · exact he.symm ▸ h0
  exact mul_left_cancel₀ (Weight.castNZ (Nat.pos_of_ne_zero he) hn) (hv n hn)

theorem dstar_wave (p : ℕ) (f : ℕ → K) (n : ℕ) :
    ((1-X^2)*derivative (starP p f)).coeff n = wave (tr p f) (n+1) := by
  rcases n with _|_|n <;>
    simp [sub_mul, coeff_X_pow_mul', coeff_derivative, tr, wave, lag, vel, mul_comm]
  exact Or.inl one_add_one_eq_two

theorem xcoeff_lag (P : K[X]) (n : ℕ) :
    (X * P).coeff n = lag (fun j => P.coeff j) n := by
  cases n <;> simp [lag]

theorem dstar_lag (p : ℕ) (f : ℕ → K) (n : ℕ) :
    (X*((1-X^2)*derivative (starP p f))).coeff n = wave (tr p f) n := by
  cases n <;> simp [dstar_wave]

omit [Fact p.Prime] [CharP K p] in
theorem boundary_coeff (b : K) {n : ℕ} (hn : n < p) :
    (2*(1+X)*(1-X^p)*Polynomial.C b).coeff n =
      2 * (seed n + lag seed n) * b := by
  rw [coeff_mul_C, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
    if_neg (Nat.not_le_of_gt hn), sub_zero]
  rcases n with _|_|n <;> simp [mul_add, lag, seed, coeff_X, two_mul]
  rw [add_mul, one_mul]

theorem seed_tr (hp : 5 < p) : Agree p (tr p (seed : ℕ → K)) seed := by
  have he : starP p (seed : ℕ → K) = 1+X^p := by
    rw [starP, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [seed, Weight.kernel, add_pow_char]
    · intro j _ hj
      simp [seed, hj]
  intro n hn
  simp only [tr, he, coeff_add, coeff_one, coeff_X_pow, if_neg (ne_of_lt hn),
    add_zero, seed]

end Four.WeightFour
end

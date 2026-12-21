import Four.W4Z
import Four.W4Rec
import Four.W4Star

/-! # Truncated transformation laws for the letters L, J and K -/
noncomputable section
namespace Four.WeightFour
open Finset Polynomial
variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

private theorem wave_l (hp : 5 < p) (f : ℕ → K) {n : ℕ} (hn : n+1 < p) :
    wave (tr p (op 1 f)) (n+1) =
      -tr p f (n+1) + tr p f n + seed n * pt p f 1 := by
  apply mul_left_cancel₀ (two_ne hp)
  have h := op_recurrence hp one_ne_zero f hn
  simp only [one_pow, div_one, one_mul, lag, seed, Nat.succ_ne_zero, if_false] at h ⊢
  linear_combination h

private theorem wave_m (hp : 5 < p) (f : ℕ → K) {n : ℕ} (hn : n+1 < p) :
    wave (tr p (op (-1) f)) (n+1) =
      tr p f n - lag (tr p f) n - (seed n + lag seed n) * pt p f (-1) := by
  apply mul_left_cancel₀ (two_ne hp)
  have h := op_recurrence hp (neg_ne_zero.mpr one_ne_zero) f (Nat.lt_of_succ_lt hn)
  rw [((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow,
    div_self (neg_ne_zero.mpr one_ne_zero)] at h
  linear_combination -h

theorem tr_l (hp : 5 < p) (f : ℕ → K) :
    Agree p (tr p (op 1 f)) (pt p (op 1 f) 1 • seed -
      (kk (tr p f - pt p f 1 • seed) + op (-1) (tr p f - pt p f 1 • seed)) +
      pt p f 1 • jj seed) := by
  refine agree_of_wave ?_ fun n hn => ?_
  · simp [tr_zero hp, jj, seed, op, kk]
  have hf : (tr p f - pt p f 1 • seed : ℕ → K) 0 = 0 := by simp [tr_zero hp, seed]
  simp only [wave_l hp f hn, wave_add, wave_sub, wave_smul, wave_seed, jj,
    wave_kk _ hf hn, wave_sign (a := (1:K)) one_ne_zero (by ring) (p:=p) (n:=n) _ hn,
    wave_sign (a := (-1:K)) (neg_ne_zero.mpr one_ne_zero) (by ring) (p:=p) (n:=n) _ hn]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, show (seed (n+1) : K) = 0 by simp [seed]]
  ring

theorem tr_sub (p : ℕ) (f g : ℕ → K) : tr p (f-g) = tr p f - tr p g := by
  funext n
  simp only [tr, starP, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib, coeff_sub]

theorem tr_j (hp : 5 < p) (f : ℕ → K) :
    Agree p (tr p (jj f)) (pt p (jj f) 1 • seed -
      kk (tr p f - pt p f 1 • seed) + (pt p f 1 + pt p f (-1)) • op 1 seed) := by
  refine agree_of_wave ?_ fun n hn => ?_
  · simp [tr_zero hp, seed, op, kk]
  have hf : (tr p f - pt p f 1 • seed : ℕ → K) 0 = 0 := by simp [tr_zero hp, seed]
  have hlag : lag (tr p f - pt p f 1 • seed) n = lag (tr p f) n - pt p f 1 * lag seed n := by
    cases n <;> simp [lag]
  rw [jj, tr_sub, wave_sub, wave_l hp f hn, wave_m hp f hn]
  simp only [wave_add, wave_sub, wave_smul, wave_seed, wave_kk _ hf hn, hlag,
    wave_sign (a := (1:K)) one_ne_zero (by ring) _ hn, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, show (seed (n+1) : K) = 0 by simp [seed]]
  ring

omit [Fact p.Prime] in
theorem tr_k (hp : 5 < p) (f : ℕ → K) (hf : f 0 = 0) :
    Agree p (tr p (kk f)) (pt p (kk f) 1 • seed - jj (tr p f)) := by
  refine agree_of_wave ?_ fun n hn => ?_
  · simp [tr_zero hp, seed, jj, op]
  have h := star_kk hp f hf
  rw [show (-2:K[X]) = Polynomial.C (-2:K) by rw [map_neg, map_ofNat]] at h
  rw [← dstar_wave, h, coeff_C_mul]
  simp only [jj, wave_sub, wave_smul, wave_seed, wave_sign (a := (1:K)) one_ne_zero
    (by ring) _ hn, wave_sign (a := (-1:K)) (neg_ne_zero.mpr one_ne_zero) (by ring) _ hn]
  change -2 * tr p f n = _
  ring

theorem tr_one (hp : 5 < p) :
    Agree p (tr p (op 1 (seed : ℕ → K))) (pt p (op (1:K) seed) 1 • seed + jj seed) := by
  refine agree_of_wave ?_ fun n hn => ?_
  · simp [tr_zero hp, seed, jj, op]
  rw [wave_l hp _ hn, seed_tr hp _ hn, seed_tr hp n (Nat.lt_of_succ_lt hn), pt_seed hp]
  simp only [jj, wave_add, wave_sub, wave_smul, wave_seed,
    wave_sign (a := (1:K)) one_ne_zero (by ring) _ hn,
    wave_sign (a := (-1:K)) (neg_ne_zero.mpr one_ne_zero) (by ring) _ hn,
    show (seed (n+1) : K) = 0 by simp [seed]]
  ring

end Four.WeightFour
end

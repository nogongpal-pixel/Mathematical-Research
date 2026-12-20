import Four.Counter

/-!
# Reduced numerators of both Guo–Schlosser truncations

For (d,r) = (5,1) and n = 12, 27, the factor [n] fails for both upper
bounds in Conjecture 3. A single criterion covers multiples of three:
if [n] divides the reduced numerator, each complete block of three indices
contributes a factor Φ₃⁵ to the common denominator and the numerator
must supply one further Φ₃. Test this necessary condition at q = 3.
-/

noncomputable section
namespace Four.Counter
open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- The original sum at a general upper bound, as a rational function. -/
def SB (b : ℕ) : RatFunc ℚ :=
  let q := algebraMap ℚ[X] (RatFunc ℚ) X
  ∑ k ∈ range (b+1), bracket q (10*k+1) * q^(5*k) * (rise q 1 k)^5 / (rise q 5 k)^5

private def N (b : ℕ) (q : R) :=
  ∑ k ∈ range (b+1), bracket q (10*k+1) * q^(5*k) *
    (rise q 1 k * rise q (5+5*k) (b-k))^5

private def D (b : ℕ) (q : R) := (rise q 5 b)^5

private lemma N_map {S : Type*} [CommRing S] (b : ℕ) (f : R →+* S) (q : R) :
    f (N b q) = N b (f q) := by
  simp only [N, bracket, rise, map_sum, map_prod, map_pow, map_mul, map_sub, map_one]

private lemma D_map {S : Type*} [CommRing S] (b : ℕ) (f : R →+* S) (q : R) :
    f (D b q) = D b (f q) := by
  simp only [D, rise, map_prod, map_pow, map_sub, map_one]

private lemma split {b k : ℕ} (q : R) (hk : k ≤ b) :
    rise q 5 b = rise q 5 k * rise q (5+5*k) (b-k) := by
  unfold rise
  conv_lhs => rw [← Nat.add_sub_of_le hk, prod_range_add]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  rw [Nat.mul_add, ← Nat.add_assoc]

private lemma cleared (b : ℕ) :
    (SB b).num * D b (X:ℚ[X]) = N b (X:ℚ[X]) * (SB b).denom := by
  have hd : D b (X:ℚ[X]) ≠ 0 := by
    intro h
    have e := congrArg (evalRingHom (0:ℚ)) h
    rw [D_map, show evalRingHom (0:ℚ) X = 0 from eval_X, _root_.map_zero] at e
    have hz : ∀ j : ℕ, (0:ℚ)^(5+5*j) = 0 := by
      intro j
      rw [pow_add, zero_pow (by decide : 5 ≠ 0), zero_mul]
    simp [D, rise, hz] at e
  apply (RatFunc.num_mul_eq_mul_denom_iff hd).mpr
  apply (eq_div_iff (RatFunc.algebraMap_ne_zero hd)).mpr
  rw [N_map, D_map]
  let q := algebraMap ℚ[X] (RatFunc ℚ) X
  have h : D b q ≠ 0 := by
    unfold q
    rw [← D_map]
    exact RatFunc.algebraMap_ne_zero hd
  simp only [SB, N, sum_mul]
  refine sum_congr rfl (fun k hk => ?_)
  have hR := split q (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [D, hR, mul_pow] at h ⊢
  rw [← mul_assoc, div_mul_cancel₀ _ (left_ne_zero_of_mul h), mul_pow, mul_assoc]

private lemma geom_factor (t : ℕ) :
    (1:ℚ[X])-X^3 ∣ 1-X^(3*t) := by
  rw [pow_mul]
  exact ⟨∑ j ∈ range t, ((X:ℚ[X])^3)^j,
    (mul_comm _ _).trans (geom_sum_mul_neg _ _) |>.symm⟩

private lemma phi_identity : (1:ℚ[X])-X^3 = phi X * (1-X) := by
  unfold phi
  ring

private lemma phi_bracket {n : ℕ} (hn : 3 ∣ n) :
    phi (X:ℚ[X]) ∣ bracket (X:ℚ[X]) n := by
  obtain ⟨t, rfl⟩ := hn
  have hx : 1 - (X:ℚ[X]) ≠ 0 := by
    simpa using (neg_ne_zero.mpr (X_sub_C_ne_zero (1:ℚ)))
  apply (mul_dvd_mul_iff_right hx).mp
  rw [bracket, geom_sum_mul_neg, ← phi_identity]
  exact geom_factor t

private lemma phi_D {b t : ℕ} (ht : 3*t ≤ b) :
    phi (X:ℚ[X])^(t*5) ∣ D b (X:ℚ[X]) := by
  rw [D, pow_mul]
  apply pow_dvd_pow_of_dvd
  rw [split X ht]
  apply dvd_mul_of_dvd_left
  clear ht
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ, rise, prod_range_succ]
    apply mul_dvd_mul
    · rw [prod_range_succ, prod_range_succ]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _
    · rw [show 5+5*(3*t+2)=3*(5*(t+1)) by ring]
      exact dvd_trans (show phi X ∣ (1:ℚ[X])-X^3 from ⟨_, phi_identity⟩) (geom_factor _)

/-- A modular evaluation certificate for a counterexample at (d,r) = (5,1). -/
private theorem criterion {b n t : ℕ} (hn : 3 ∣ n) (ht : 3*t ≤ b)
    (he : N b (3:ℤ) % (13^(1+t*5)) ≠ 0) :
    ¬bracket (X:ℚ[X]) n ∣ (SB b).num := by
  intro h
  have hp := dvd_trans (phi_bracket hn) h
  have cop := (RatFunc.isCoprime_num_denom (SB b)).of_isCoprime_of_dvd_left hp
  have hd : phi (X:ℚ[X])^(1+t*5) ∣ N b (X:ℚ[X]) := by
    apply (cop.pow_left (m := 1+t*5)).dvd_of_dvd_mul_right
    rw [← cleared b, pow_add, pow_one]
    exact mul_dvd_mul hp (phi_D ht)
  let f := Int.castRingHom ℚ
  have hm : (phi (X:ℤ[X])^(1+t*5)).map f ∣ (N b (X:ℤ[X])).map f := by
    change (mapRingHom f) _ ∣ (mapRingHom f) _
    rw [N_map, _root_.map_pow]
    simp only [phi, _root_.map_pow, _root_.map_add, _root_.map_one]
    rw [show mapRingHom f X = X from map_X f]
    exact hd
  have hZ := (map_dvd_map f Int.cast_injective (phi_monic.pow _)).mp hm
  let g := evalRingHom (3:ℤ)
  have hz : g (phi (X:ℤ[X])^(1+t*5)) ∣ g (N b (X:ℤ[X])) := _root_.map_dvd g hZ
  rw [N_map, _root_.map_pow] at hz
  simp only [phi, _root_.map_pow, _root_.map_add, _root_.map_one] at hz
  rw [show g X = 3 from eval_X, show (3:ℤ)^2+(3+1)=13 by norm_num] at hz
  exact he (Int.emod_eq_zero_of_dvd hz)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

/-- The upper bounds M = 7 and n−1 = 11 both fail at n = 12. -/
theorem counterexample12 :
    (¬bracket (X:ℚ[X]) 12 ∣ (SB 7).num) ∧
    (¬bracket (X:ℚ[X]) 12 ∣ (SB 11).num) := by
  refine ⟨counterexample, criterion (t := 3) (by decide) (by decide) ?_⟩
  decide +kernel

/-- The upper bounds M = 16 and n−1 = 26 both fail at odd n = 27. -/
theorem counterexample27 :
    (¬bracket (X:ℚ[X]) 27 ∣ (SB 16).num) ∧
    (¬bracket (X:ℚ[X]) 27 ∣ (SB 26).num) := by
  constructor
  · apply criterion (t := 5) (by decide) (by decide)
    decide +kernel
  · apply criterion (t := 8) (by decide) (by decide)
    decide +kernel

end Four.Counter
end

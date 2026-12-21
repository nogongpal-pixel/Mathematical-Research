import LadderBox.Gamma
import LadderBox.Binomial
import LadderBox.Conditional
/-! Finite binomial averaging, the diagonal decomposition and the
asymptotic expansion of the average of the sector factors. -/

noncomputable section
namespace LadderBox.Sector
open Finset

/-- The independent binomial counts are unsorted in this definition. -/
def average (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n+1), ∑ p ∈ range (n+1), ((n.choose k : ℝ) * n.choose p / 4^n) * f k p

private theorem upper (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ k p, n < p → f k p = 0) :
    (∑ k ∈ range (n+1), ∑ p ∈ range (n+1), if k ≤ p then f k p else 0) =
    ∑ t ∈ range (n+1), ∑ k ∈ range (n-t+1), f k (k+t) := by
  calc
    _ = ∑ k ∈ range (n+1), ∑ t ∈ range (n+1), f k (k+t) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have h := sum_range_add (fun p => if k ≤ p then f k p else 0) k (n-k+1)
      rw [show k+(n-k+1) = n+1 by omega] at h
      rw [h, sum_eq_zero (fun p hp => if_neg (not_le.mpr (mem_range.mp hp))), zero_add]
      simp only [Nat.le_add_right, if_true]
      exact sum_subset (range_mono (by omega)) fun t _ ht =>
        hf _ _ (by simp only [mem_range] at ht; omega)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => Eq.symm ?_
      exact sum_subset (range_mono (by omega)) fun k _ hk =>
        hf _ _ (by simp only [mem_range] at hk; omega)

theorem average_min (n : ℕ) (f : ℕ → ℝ) :
    average n (fun k p => f (min k p)) =
    ∑ t ∈ range (n+1), ((if t=0 then 1 else 2) / (4:ℝ)^n) *
      ∑ k ∈ range (n-t+1), f k * diagWeight n t k := by
  let V (k p : ℕ) := (if k=p then (1:ℝ) else 2) *
    ((n.choose k : ℝ) * n.choose p / 4^n) * f k
  let U (k p : ℕ) := if k ≤ p then V k p else 0
  have m : average n (fun k p => f (min k p)) =
      ∑ k ∈ range (n+1), ∑ p ∈ range (n+1), U k p := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    conv_rhs => rw [two_mul]; rhs; rw [sum_comm]
    simp only [average, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy k p with h|h|h
    · simp [U, V, h.le, h.ne, not_le.mpr h]; ring
    · subst p; simp [U, V]; ring
    · simp [U, V, h.le, h.ne, not_le.mpr h]; ring
  rw [m, show U = (fun k p => if k ≤ p then V k p else 0) from rfl,
    upper n V (fun k p hp => by simp [V, Nat.choose_eq_zero_of_lt hp])]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : k = k+t ↔ t=0 := by omega
  simp only [V, he, diagWeight]
  ring

theorem average_affine (n : ℕ) (a b : ℝ) :
    average n (fun k p => a + b*(2*(min k p:ℕ)- (n:ℝ))) = a - b*n*tieMass n := by
  rw [average_min n (fun k => a + b*(2*(k:ℝ)-n))]
  calc
    _ = ∑ t ∈ range (n+1), (a-b*t)*gapMass n t := by
      refine sum_congr rfl fun t ht => ?_
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      have hz := condMoment_one ht'
      simp only [condMoment, pow_one, div_eq_zero_iff] at hz
      have hp : 0 < ∑ k ∈ range (n-t+1), diagWeight n t k := by
        rw [diagWeight_sum ht']
        exact_mod_cast Nat.choose_pos (show n-t ≤ 2*n by omega)
      have hs := hz.resolve_right hp.ne'
      rw [gapMass_eq_sum ht', Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hw : (∑ k ∈ range (n-t+1), (a + b*(2*(k:ℝ)-n))*diagWeight n t k) =
          (a-b*t)*(∑ k ∈ range (n-t+1), diagWeight n t k) +
          b*(∑ k ∈ range (n-t+1), (2*(k:ℝ)+t-n)*diagWeight n t k) := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      rw [hw, hs]
      unfold diagWeight
      ring
    _ = _ := by
      simp only [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, gapMass_sum]
      have h := gapMoment_one n
      simp only [gapMoment, pow_one] at h
      rw [h]
      ring

open Filter Topology Asymptotics

theorem average_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    average n (fun k p => f k p + g k p) = average n f + average n g := by
  simp only [average, mul_add, sum_add_distrib]

theorem average_sub (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    average n (fun k p => f k p - g k p) = average n f - average n g := by
  simp only [average, mul_sub, sum_sub_distrib]

theorem average_mul (n : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    average n (fun k p => a * f k p) = a * average n f := by
  simp only [average, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem average_bound (n : ℕ) (f : ℕ → ℕ → ℝ → ℝ)
    (h : ∀ k p, k ≤ n → p ≤ n → f k p =O[𝓝 (0:ℝ)] (fun q => q^4)) :
    (fun q => average n (fun k p => f k p q)) =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  unfold average
  refine IsBigO.sum fun k hk => IsBigO.sum fun p hp => ?_
  exact (h k p (Nat.le_of_lt_succ (mem_range.mp hk))
    (Nat.le_of_lt_succ (mem_range.mp hp))).const_mul_left _

/-- Quadratic coefficient before averaging the sector prefactor. -/
def G₂ (n k : ℕ) (L : ℝ) : ℝ :=
  (2*(k:ℝ)^2+n/2)*zetaNat 2 + (2*(k:ℝ)-n)^2*L^2/2

/-- Cubic coefficient before averaging the sector prefactor. -/
def G₃ (n k : ℕ) (L : ℝ) : ℝ :=
  (8*(k:ℝ)^3+n-2*k)*zetaNat 3/3 +
  (2*(k:ℝ)-n)*(2*(k:ℝ)^2+n/2)*zetaNat 2*L + (2*(k:ℝ)-n)^3*L^3/6

/-- The bulk term alone. Boundary corrections first enter at quadratic order. -/
theorem average_G_cubic (n : ℕ) (L : ℝ) :
    (fun q => average n (fun k p => G n (min k p) L q) -
      (1 - q*n*tieMass n*L +
       q^2*average n (fun k p => G₂ n (min k p) L) +
       q^3*average n (fun k p => G₃ n (min k p) L))) =O[𝓝 (0:ℝ)] (fun q => q^4) := by
  let R (k p : ℕ) (q : ℝ) := G n (min k p) L q -
      (1 + q*L*(2*(min k p:ℕ)-(n:ℝ)) + q^2*G₂ n (min k p) L + q^3*G₃ n (min k p) L)
  have h : ∀ k p, k ≤ n → p ≤ n → R k p =O[𝓝 (0:ℝ)] (fun q => q^4) := by
    intro k p hk _
    exact (G_cubic (le_trans (min_le_left k p) hk) L).congr_left fun q => by
      unfold R G₂ G₃
      ring
  refine (average_bound n R h).congr_left fun q => ?_
  unfold R
  rw [average_sub, average_add, average_add, average_affine, average_mul, average_mul]
  ring

theorem average_G_linear (n : ℕ) (L : ℝ) :
    (fun q => average n (fun k p => G n (min k p) L q) -
      (1 - q*n*tieMass n*L)) =O[𝓝 (0:ℝ)] (fun q => q^2) := by
  have h₄ := (average_G_cubic n L).trans
    (isLittleO_pow_pow (by decide : 2 < 4)).isBigO
  have h₂ := (isBigO_refl (fun q : ℝ => q^2) (𝓝 0)).const_mul_left
    (average n (fun k p => G₂ n (min k p) L))
  have h₃ := (isLittleO_pow_pow (𝕜 := ℝ) (by decide : 2 < 3)).isBigO.const_mul_left
    (average n (fun k p => G₃ n (min k p) L))
  exact ((h₄.add h₂).add h₃).congr_left fun q => by ring

/-- Test polynomial in B = 2 min(k,p) - n. -/
def poly3 (a b c d x : ℝ) := a+b*x+c*x^2+d*x^3

/-- All first three raw moments of B at once. The factor 2n-1 clears
the denominator in the conditional second moment. -/
theorem average_poly3 (n : ℕ) (a b c d : ℝ) :
    (2*(n:ℝ)-1)*average n (fun k p => poly3 a b c d (2*(min k p:ℕ)-(n:ℝ))) =
      (2*(n:ℝ)-1)*(a-b*n*tieMass n + c*n) - d*n^2*(5*n-4)*tieMass n := by
  rw [average_min n (fun k => poly3 a b c d (2*(k:ℝ)-n)), mul_sum]
  calc
    _ = ∑ t ∈ range (n+1), ((2*(n:ℝ)-1)*poly3 a b c d (-(t:ℝ)) +
        (c-3*d*t)*(n^2-(t:ℝ)^2))*gapMass n t := by
      refine sum_congr rfl fun t ht => ?_
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      have hz (j : ℕ) (hj : Odd j) := condMoment_odd ht' hj
      have hp : 0 < ∑ k ∈ range (n-t+1), diagWeight n t k := by
        rw [diagWeight_sum ht']
        exact_mod_cast Nat.choose_pos (show n-t ≤ 2*n by omega)
      have h₁ := hz 1 ⟨0,rfl⟩
      have h₃ := hz 3 ⟨1,rfl⟩
      simp only [condMoment, pow_one, div_eq_zero_iff, hp.ne', or_false] at h₁ h₃
      let D (x : ℝ) := (2*(n:ℝ)-1)*poly3 a b c d (-x) + (c-3*d*x)*(n^2-x^2)
      have hdiag :
          (2*(n:ℝ)-1)*(∑ k ∈ range (n-t+1), poly3 a b c d (2*(k:ℝ)-n)*diagWeight n t k) =
          D t*(∑ k ∈ range (n-t+1), diagWeight n t k) := by
        have h₂ := diagWeight_second ht'
        have h := congrArg (fun x => (2*(n:ℝ)-1)*(b-2*c*t+3*d*t^2)*x) h₁
        have g := congrArg (fun x => (2*(n:ℝ)-1)*d*x) h₃
        simp only [mul_zero] at h g
        have e := congrArg (fun x => (c-3*d*t)*x) (sub_eq_zero.mpr h₂)
        simp only [mul_zero] at e
        conv_rhs =>
          rw [← add_zero (D t * _), ← h]
          rw [← add_zero (_ + _ : ℝ), ← g]
          rw [← add_zero (_ + _ : ℝ), ← e]
        simp only [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by unfold D poly3; ring
      rw [mul_left_comm, hdiag, gapMass_eq_sum ht', Nat.cast_sum]
      simp only [Nat.cast_mul, diagWeight, D]
      ring
    _ = _ := by
      let N := (n:ℝ)
      have h : (2*N-1)*(a-b*n*tieMass n + c*n) - d*n^2*(5*n-4)*tieMass n =
          ((2*N-1)*a+c*N^2)*(∑ t ∈ range (n+1), gapMass n t) +
          (-(2*N-1)*b-3*d*N^2)*gapMoment n 1 +
          ((2*N-1)*c-c)*gapMoment n 2 +
          (-(2*N-1)*d+3*d)*gapMoment n 3 := by
        rw [gapMass_sum, gapMoment_one, gapMoment_two, gapMoment_three]
        unfold N
        ring
      rw [h]
      simp only [gapMoment, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold poly3 N; ring

end LadderBox.Sector
end

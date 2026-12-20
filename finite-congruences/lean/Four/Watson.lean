import Four.NiBase

/-! An elementary two-step telescoping proof of the odd terminating Watson sum. -/
namespace Four.Ni
open Finset
variable {R : Type*} [CommRing R]

private lemma cert (q L z : R) :
    z * ((1-q*L)^2 * (1-L*z)*(1-q*L*z) -
      (1-L)^2*(q*L-z)*(q*L-q*z)) =
    (q*L*L-1) * ((q*L-z)*(1-L*z)*(1-q*z^2) -
      (q*L)*(1-z)^2*(1-z^2)) := by ring

private lemma shift (q a : R) (k : ℕ) :
    (1-a) * poch q (a*q) k = poch q a k * (1-a*q^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [poch_succ, poch_succ, ← mul_assoc, ih, pow_succ]; ring

private lemma shift2 (q a : R) (k : ℕ) :
    (1-a)*(1-a*q) * poch q (a*q*q) k =
       poch q a k * (1-a*q^k)*(1-a*q*q^k) := by
  rw [mul_assoc, shift, ← mul_assoc, shift]

private lemma invStep {q a : R} {u : ℕ → R} {k : ℕ}
    (h0 : poch q a k * u k = 1) (h1 : poch q a (k+1) * u (k+1) = 1) :
    (1-a*q^k) * u (k+1) = u k := by
  apply (isUnit_of_mul_eq_one _ _ h0).mul_left_cancel
  rw [h0, ← mul_assoc, ← poch_succ, h1]

private lemma stepUnit {q : R} {u : ℕ → R} {k : ℕ}
    (h1 : poch q q (k+1) * u (k+1) = 1) :
    IsUnit (1-q^(k+1)) := by
  apply isUnit_of_mul_eq_one _ (poch q q k * u (k+1))
  rw [← mul_assoc, mul_comm _ (poch _ _ _), pow_succ', ← poch_succ, h1]

private def core (q x L : R) (u v : ℕ → R) (k : ℕ) :=
  poch q x k * poch q L k * poch (q^2) q k * u k^3 * v k

private def bd (q x L : R) (u v : ℕ → R) (k : ℕ) :=
  core q x L u v k * (1-q^k)^2 * (1-(q^k)^2)

private lemma bdStep {q x : R} (L : R) (u v : ℕ → R) (m k : ℕ)
    (hx : x*q^m = 1)
    (hu : ∀ j ≤ m, poch q q j * u j = 1)
    (hv : ∀ j ≤ m, poch q (-q) j * v j = 1)
    (hk : k ≤ m) :
    bd q x L u v (k+1) =
      core q x L u v k * (1-x*q^k) * (1-L*q^k)*(1-q*(q^k)^2) := by
  rcases hk.eq_or_lt with e|h
  · subst k
    simp only [bd, core, poch_succ, hx, sub_self, mul_zero, zero_mul]
  have iu := invStep (hu k hk) (hu (k+1) h)
  have iv := invStep (hv k hk) (hv (k+1) h)
  have hpow : (q^2)^k = (q^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [bd, core, poch_succ, hpow, pow_succ' q k]
  rw [← iu, ← iv]
  ring

private lemma shiftX (q x L : R) (k : ℕ) (hx : x*(q*L) = 1) :
    (1-L)*(1-q*L)*q * poch q (x*q*q) k =
      poch q x k * (q*L-q^k)*(q*L-q*q^k) := by
  have ha (z : R) : (q*L)*(1-x*z) = q*L-z := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ x, hx, one_mul]
  calc
    _ = (q*L)^2 * ((1-x)*(1-x*q) * poch q (x*q*q) k) := by
      rw [← mul_assoc, show (q*L)^2 * ((1-x)*(1-x*q)) = (1-L)*(1-q*L)*q by
        rw [show (q*L)^2 * ((1-x)*(1-x*q)) = (q*L-x*(q*L))*(q*L-x*(q*L)*q) by ring, hx]
        ring]
    _ = _ := by
      rw [shift2, ← ha (q^k), ← ha (q*q^k)]
      ring

private lemma rightShift (q L : R) (k : ℕ) :
    (1-L)*(1-q*L) * poch q (L*q*q) k =
      poch q L k * (1-L*q^k)*(1-q*L*q^k) := by
  rw [mul_comm q L, shift2]

private lemma certStep (q x L z a b c : R)
    (hx : x*(q*L) = 1)
    (h₁ : (1-L)*(1-q*L)*a = c*(1-L*z)*(1-q*L*z))
    (h₂ : (1-L)*(1-q*L)*q*b = c*(q*L-z)*(q*L-q*z)) :
    (1-L)*(1-q*L) * ((1-q*L)^2*(a*z)-q*(1-L)^2*(b*z)) =
      (q*L)*(q*L*L-1)*(c*(1-x*z)*(1-L*z)*(1-q*z^2) - c*(1-z)^2*(1-z^2)) := by
  have h : q*L*(1-x*z) = q*L-z := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm _ x, hx, one_mul]
  linear_combination (1-q*L)^2*z*h₁ - (1-L)^2*z*h₂ + c*cert q L z -
    (q*L*L-1)*c*(1-L*z)*(1-q*z^2)*h

private lemma difference (q x L : R) (u v : ℕ → R) (k : ℕ)
    (hx : x*(q*L) = 1) :
    (1-L)*(1-q*L) *
    ((1-q*L)^2*(core q x (L*q*q) u v k * q^k) -
      q*(1-L)^2*(core q (x*q*q) L u v k * q^k)) =
    (q*L)*(q*L*L-1)*(core q x L u v k * (1-x*q^k)*(1-L*q^k)*(1-q*(q^k)^2)
       - bd q x L u v k) := by
  apply certStep q x L (q^k) _ _ _ hx
  · unfold core
    linear_combination (poch q x k * poch (q^2) q k * u k^3 * v k) * rightShift q L k
  · unfold core
    linear_combination (poch q L k * poch (q^2) q k * u k^3 * v k) * shiftX q x L k hx

private lemma truncate (q x L : R) (u v : ℕ → R) (m : ℕ) (hx : x*q^m = 1) :
    ∑ k ∈ range (m+2+1), core q x L u v k * q^k =
    ∑ k ∈ range (m+1), core q x L u v k * q^k := by
  have hz : poch q x (m+1) = 0 := by rw [poch_succ, hx, sub_self, mul_zero]
  have hz' : poch q x (m+2) = 0 := by rw [poch_succ, hz, zero_mul]
  rw [sum_range_succ, sum_range_succ]
  simp only [core, hz', hz, zero_mul, add_zero]

/-- The odd and even Watson sums separately obey the same two-step recursion. -/
theorem watson_step (q x : R) (u v : ℕ → R) (m : ℕ)
    (hx : x*q^(m+2) = 1)
    (hu : ∀ j ≤ m+2, poch q q j * u j = 1)
    (hv : ∀ j ≤ m+2, poch q (-q) j * v j = 1) :
    (1-q^(m+2))^2 * watson q x u v (m+2) =
      q*(1-q^(m+1))^2 * watson q (x*q*q) u v m := by
  let L := q^(m+1)
  have hL : q*L = q^(m+2) := (pow_succ' q (m+1)).symm
  have hL' : L*q*q = q^(m+2+1) := by simp only [L, pow_succ]
  have hx' : (x*q*q) * q^m = 1 := by
    rw [← hx, pow_succ, pow_succ]
    ring
  have hA := stepUnit (hu (m+1) (by omega))
  have hB := stepUnit (hu (m+2) le_rfl)
  have hh : x*(q*L) = 1 := by rw [hL,hx]
  apply (hA.mul hB).mul_left_cancel
  apply sub_eq_zero.mp
  rw [← mul_sub]
  change (1-L)*(1-q^(m+2)) *
      ((1-q^(m+2))^2 * (∑ k ∈ range (m+2+1), core q x (q^(m+2+1)) u v k * q^k) -
       q*(1-L)^2 * (∑ k ∈ range (m+1), core q (x*q*q) L u v k * q^k)) = 0
  rw [← truncate _ _ _ _ _ _ hx', ← hL', ← hL, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  calc
    _ = ∑ k ∈ range (m+2+1), (q*L)*(q*L*L-1) *
        (bd q x L u v (k+1) - bd q x L u v k) := by
      apply sum_congr rfl
      intro k hk
      rw [bdStep L u v (m+2) k hx hu hv (Nat.le_of_lt_succ (mem_range.mp hk))]
      exact difference q x L u v k hh
    _ = 0 := by
      rw [← mul_sum, sum_range_sub]
      simp [bd, core, poch_succ q x (m+2), hx]

private lemma oneCase (q x : R) (u v : ℕ → R)
    (hx : x*q^1 = 1)
    (hu : ∀ j ≤ 1, poch q q j * u j = 1)
    (hv : ∀ j ≤ 1, poch q (-q) j * v j = 1) :
    watson q x u v 1 = 0 := by
  have u0 := hu 0 (by decide)
  have v0 := hv 0 (by decide)
  have u1 := hu 1 le_rfl
  have v1 := hv 1 le_rfl
  simp only [poch_zero, one_mul] at u0 v0
  simp only [poch_succ, poch_zero, pow_zero, mul_one, one_mul] at u1 v1
  rw [watson, sum_range_succ, sum_range_one]
  simp only [poch_succ, poch_zero, u0, v0, pow_one, pow_zero, one_pow, mul_one, one_mul]
  have hx' : x*q = 1 := by simpa using hx
  have hh : (1-x)*q = -(1-q) := by rw [sub_mul, hx', one_mul]; ring
  calc
    _ = 1 - ((1-q)*u 1)^3*((1- -q)*v 1) := by
      linear_combination (1-q^2)*(1-q)*u 1^3*v 1 * hh
    _ = 0 := by rw [u1, v1, one_pow, one_mul, sub_self]

theorem watson_odd (q x : R) (u v : ℕ → R) (m : ℕ) (ho : Odd m)
    (hx : x*q^m = 1) (hu : ∀ j ≤ m, poch q q j * u j = 1)
    (hv : ∀ j ≤ m, poch q (-q) j * v j = 1) : watson q x u v m = 0 := by
  obtain ⟨k,rfl⟩ := ho
  induction k generalizing x with
  | zero => exact oneCase q x u v hx hu hv
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+2 by omega] at hx hu hv ⊢
    have h := watson_step q x u v (2*k+1) hx hu hv
    have hz : x*q*q*q^(2*k+1) = 1 := by
      rw [← hx, pow_succ, pow_succ]
      ring
    rw [ih _ hz (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega)), mul_zero] at h
    apply ((stepUnit (hu _ le_rfl)).pow 2).mul_left_cancel
    rwa [mul_zero]

end Four.Ni

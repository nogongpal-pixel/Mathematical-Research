import Four.Ni

/-! A terminating q-Chu evaluation for the first row of Ni's double sum.
Only the factors of the supplied shifted factorials are cancelled. -/
namespace Four.Ni
open Finset
variable {R : Type*} [CommRing R]

private lemma shift (Q a : R) (k : ℕ) :
    (1-a) * poch Q (a*Q) k = (1-a*Q^k) * poch Q a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [poch_succ, poch_succ, ← mul_assoc, ih, pow_succ', ← mul_assoc a Q]
    ring

private lemma inverse_step (Q : R) (u : ℕ → R) (k : ℕ)
    (h : poch Q Q k * u k = 1) (h' : poch Q Q (k+1) * u (k+1) = 1) :
    (1-Q^(k+1))*u (k+1) = u k := by
  rw [poch_succ, ← pow_succ'] at h'
  linear_combination u k * h' - ((1-Q^(k+1))*u (k+1))*h

private lemma unit_step (Q : R) (u : ℕ → R) (m : ℕ)
    (hu : poch Q Q (m+1) * u (m+1) = 1) : IsUnit (1-Q^(m+1)) := by
  rw [poch_succ, ← pow_succ'] at hu
  apply isUnit_of_mul_eq_one _ (poch Q Q m * u (m+1))
  rw [← mul_assoc, mul_comm (1-Q^(m+1)), hu]

private def term (Q x M : R) (u : ℕ → R) (k : ℕ) :=
  poch Q x k * poch Q M k * u k^2

private def boundary (Q x M : R) (u : ℕ → R) (k : ℕ) :=
  term Q x M u k * (1-Q^k)^2

private lemma boundary_end (Q x M : R) (u : ℕ → R) (m : ℕ) (hx : x*Q^m = 1) :
    boundary Q x M u (m+1) = 0 := by
  simp [boundary, term, poch_succ, hx]

private lemma boundary_step (Q x M : R) (u : ℕ → R) (m : ℕ) (hx : x*Q^m = 1)
    (hu : ∀ j ≤ m, poch Q Q j * u j = 1) (k : ℕ) (hk : k ≤ m) :
    boundary Q x M u (k+1) = term Q x M u k * ((1-x*Q^k)*(1-M*Q^k)) := by
  rcases hk.eq_or_lt with rfl | hlt
  · rw [boundary_end _ _ _ _ _ hx, hx, sub_self, zero_mul, mul_zero]
  · have h := inverse_step Q u k (hu k hk) (hu _ hlt)
    rw [boundary, term, term, poch_succ, poch_succ, ← h]
    ring

private lemma telescope (Q x M : R) (u : ℕ → R) (m : ℕ) (hx : x*Q^m = 1)
    (hM : x*M = 1) (hu : ∀ j ≤ m, poch Q Q j * u j = 1) (k : ℕ) (hk : k ≤ m) :
    (1-M)^2 * (term Q x M u k * Q^k) =
    M * (boundary Q x M u k - boundary Q x M u (k+1)) := by
  rw [boundary_step Q x M u m hx hu k hk, boundary]
  linear_combination term Q x M u k * (M*(Q^k)^2-Q^k) * hM

private lemma companion_zero (Q x : R) (u : ℕ → R) (m : ℕ) (hx : x*Q^(m+1) = 1)
    (hu : ∀ j ≤ m+1, poch Q Q j * u j = 1) :
    ∑ k ∈ range (m+1+1), term Q x (Q^(m+1)) u k * Q^k = 0 := by
  apply ((unit_step Q u m (hu _ le_rfl)).pow 2).mul_left_cancel
  rw [mul_zero, mul_sum]
  calc
    _ = ∑ k ∈ range (m+1+1), Q^(m+1) *
          (boundary Q x (Q^(m+1)) u k - boundary Q x (Q^(m+1)) u (k+1)) := by
        refine sum_congr rfl fun k hk => ?_
        exact telescope Q x _ u _ hx hx hu k (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = 0 := by
        rw [← mul_sum, sum_range_sub', boundary_end _ _ _ _ _ hx]
        simp [boundary]

private lemma contiguous (Q x M : R) (u : ℕ → R) (k : ℕ)
    (hx : x*M = 1) (hc : IsUnit (1-M)) :
    term Q x (M*Q) u k + M * term Q (x*Q) M u k =
      (1+M) * term Q x M u k := by
  have h : (1-M)*poch Q (x*Q) k = (Q^k-M)*poch Q x k := by
    linear_combination -M * shift Q x k + (poch Q (x*Q) k - Q^k*poch Q x k) * (-hx)
  apply hc.mul_left_cancel
  unfold term
  linear_combination
    poch Q x k * u k^2 * shift Q M k + M * poch Q M k * u k^2 * h

private def partialSum (Q x : R) (u : ℕ → R) (m : ℕ) :=
  ∑ k ∈ range (m+1), term Q x (Q^(m+1)) u k * Q^k

private lemma partialSum_step (Q x : R) (u : ℕ → R) (m : ℕ) (hx : x*Q^(m+1) = 1)
    (hu : ∀ j ≤ m+1, poch Q Q j * u j = 1) :
    partialSum Q x u (m+1) = -(Q^(m+1)) * partialSum Q (x*Q) u m := by
  have he : partialSum Q (x*Q) u m =
      ∑ k ∈ range (m+1+1), term Q (x*Q) (Q^(m+1)) u k * Q^k := by
    have hprev : x*Q*Q^m = 1 := by rw [mul_assoc, ← pow_succ', hx]
    rw [partialSum, sum_range_succ _ (m+1)]
    simp only [term, poch_succ Q (x*Q) m, hprev, sub_self, mul_zero, zero_mul, add_zero]
  rw [neg_mul, eq_neg_iff_add_eq_zero, he, partialSum, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ k ∈ range (m+1+1), (1+Q^(m+1)) * (term Q x (Q^(m+1)) u k * Q^k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ Q (m+1), ← mul_assoc (Q^(m+1)), ← add_mul,
        contiguous Q x _ u k hx (unit_step Q u m (hu _ le_rfl)), mul_assoc]
    _ = 0 := by rw [← mul_sum, companion_zero Q x u m hx hu, mul_zero]

/-- A self-contained terminating q-Chu evaluation over a commutative ring. -/
theorem q_chu (Q x : R) (u : ℕ → R) (m : ℕ) (hx : x*Q^m = 1)
    (hu : ∀ j ≤ m, poch Q Q j * u j = 1) :
    (∑ k ∈ range (m+1), poch Q x k * poch Q (Q^(m+1)) k * u k^2 * Q^k) =
      (-1)^m * Q^(m*(m+1)/2) := by
  change partialSum Q x u m = _
  induction m generalizing x with
  | zero =>
    have h := hu 0 le_rfl
    simp only [poch_zero, one_mul] at h
    simp [partialSum, term, h]
  | succ m ih =>
    have hprev : x*Q*Q^m = 1 := by rw [mul_assoc, ← pow_succ', hx]
    have he : (m+1)*(m+1+1)/2 = m*(m+1)/2 + (m+1) := by
      have eq : (m+1)*(m+1+1) = m*(m+1) + 2*(m+1) := by ring
      omega
    rw [partialSum_step Q x u m hx hu, ih _ hprev (fun j hj => hu j (by omega)),
      he, pow_add Q, pow_succ (-1:R) m]
    ring

/-- The initial row of Ni's sum after the square-zero deformation. -/
theorem row_zero (q Q x : R) (u : ℕ → R) (m : ℕ) (hQ : q^2 = Q) (hx : x*Q^m = 1)
    (hs : (1-q*Q^m)^2 = 0) (hu : ∀ j ≤ m, poch Q Q j * u j = 1) :
    row q Q u m 0 = (-1)^m * Q^(m*(m+1)/2) := by
  rw [← q_chu Q x u m hx hu, row]
  refine sum_congr rfl fun k _ => ?_
  change poch Q q (k+0) * poch Q q k * u k^2 * Q^k = _
  rw [Nat.add_zero, ← sq, deform q Q x m hQ hx hs]

end Four.Ni

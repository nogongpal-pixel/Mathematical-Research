import Std

/-!
# The two ACKO series and their partial-theta expression

The base sequence `p` is arbitrary. All coefficients are computed with finite
sums; no analytic convergence or infinite sums are needed. The odd and even
string lengths are split *before* any rearrangement.
-/

namespace ACKO

/-- The triangular number T_r. -/
def bridgeTri (r : Nat) : Nat := r * (r + 1) / 2

/-- The exponent ar + binom(r, 2). -/
def bridgeExp (a r : Nat) : Nat := a * r + bridgeTri (r - 1)

/-- Coefficient of q^n after shifting a series by q^d. -/
def bridgeCoeff (p : Nat → Int) (n d : Nat) : Int :=
  if d ≤ n then p (n - d) else 0

/-- Contribution of the length r term, with the two binomials expanded. -/
def bridgeRow (p : Nat → Int) (k n r : Nat) : Int :=
  let S := bridgeExp (2*k-1) r
  let T := bridgeTri r
  let U := 2*r + 2*k
  bridgeCoeff p n S - bridgeCoeff p n (S+T) -
    bridgeCoeff p n (S+U) + bridgeCoeff p n (S+T+U)

/-- Sum the indicated parity of lengths from 1 to the last argument inclusive. -/
def bridgeSum (w : Nat → Int) (bit : Nat) : Nat → Int
  | 0 => 0
  | r+1 => bridgeSum w bit r + if (r+1)%2 = bit then w (r+1) else 0

/-- Odd lengths in the first series of ACKO, §3. -/
def A (p : Nat → Int) (k n : Nat) : Int := bridgeSum (bridgeRow p k n) 1 n

/-- Even lengths in the second series of ACKO, §3. -/
def B (p : Nat → Int) (k n : Nat) : Int := bridgeSum (bridgeRow p k n) 0 n

private def thetaTail (F : Nat → Nat → Int) (s a n r : Nat) : Int :=
  bridgeCoeff (F (a+r)) n (s * bridgeExp a r)

/-- The residual term after processing lengths 1 through r. -/
private def residue (F G : Nat → Nat → Int) (k n r : Nat) : Int :=
  thetaTail F 1 (2*k-1) n r - thetaTail F 1 (2*k) n (r+1) -
  thetaTail G 2 k n r + thetaTail G 2 k n (r+1)

private theorem telescope (w Z : Nat → Int)
    (h : ∀ r, w (r+1) = Z r + Z (r+1)) (m : Nat) :
    bridgeSum w 1 m - bridgeSum w 0 m =
    Z 0 + (if m%2 = 1 then Z m else -Z m) := by
  induction m with
  | zero => simp [bridgeSum] <;> omega
  | succ m ih =>
    rw [bridgeSum, bridgeSum, h]
    split at ih <;> split <;> split <;> omega

private theorem tri_step (r : Nat) :
    bridgeTri r = bridgeTri (r-1) + r := by
  cases r <;> simp [bridgeTri, Nat.succ_mul, Nat.mul_succ]
  omega

private theorem exp_step (a r : Nat) :
    bridgeExp a (r+1) = bridgeExp a r + (a+r) := by
  simp [bridgeExp, tri_step r, Nat.mul_succ] <;> omega

private theorem exp_pair (k r : Nat) (hk : 0 < k) :
    bridgeExp (2*k-1) r + bridgeTri r = 2 * bridgeExp k r := by
  have hid : (2*k-1)*r + r = 2*(k*r) := by
    rw [← Nat.succ_mul, show (2*k-1).succ = 2*k by omega, Nat.mul_assoc]
  simp [bridgeExp, tri_step r] <;> omega

private theorem exp_shift (k r : Nat) (hk : 0 < k) :
    bridgeExp (2*k-1) r + (2*r + 2*k) = bridgeExp (2*k) (r+1) := by
  have hid : (2*k-1)*r + r = (2*k)*r := by
    rw [← Nat.succ_mul, show (2*k-1).succ = 2*k by omega]
  simp [bridgeExp, Nat.mul_succ, tri_step r] <;> omega

private theorem exp_both (k r : Nat) (hk : 0 < k) :
    bridgeExp (2*k-1) r + bridgeTri r + (2*r + 2*k) = 2 * bridgeExp k (r+1) := by
  rw [exp_pair k r hk, exp_step] <;> omega

/-- A truncated partial theta sum removes one leading monomial at each step. -/
private theorem tail_step (p : Nat → Int) (F : Nat → Nat → Int) (s : Nat)
    (hF : ∀ a n : Nat, 0 < a →
      F a n = if s*a ≤ n then p (n-s*a) - F (a+1) (n-s*a) else 0)
    (a n r : Nat) (ha : 0 < a) :
    thetaTail F s a n r + thetaTail F s a n (r+1) =
    bridgeCoeff p n (s * bridgeExp a (r+1)) := by
  simp only [thetaTail, bridgeCoeff, exp_step, Nat.mul_add, ← Nat.add_assoc]
  rw [hF (a+r) _ (by omega), Nat.mul_add, Nat.sub_sub, ← Nat.add_assoc]
  split <;> split <;> (try split) <;> omega

private theorem tail_end (F : Nat → Nat → Int)
    (h0 : ∀ i, 0 < i → F i 0 = 0)
    (s a n r : Nat) (hs : 0 < s) (ha : 0 < a) (hn : n ≤ r) :
    thetaTail F s a n r = 0 := by
  have hr : r ≤ a*r := Nat.le_mul_of_pos_left r ha
  have hr' : bridgeExp a r ≤ s * bridgeExp a r := Nat.le_mul_of_pos_left _ hs
  have hn' : n ≤ s * bridgeExp a r :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans hn hr) (Nat.le_add_right _ _)) hr'
  simp [thetaTail, bridgeCoeff, Nat.sub_eq_zero_of_le hn', h0 (a+r) (by omega)]

/-- The two contributions shifted by U_r occur at the next length. -/
private theorem row_residue (p : Nat → Int) (F G : Nat → Nat → Int)
    (hf : ∀ a n : Nat, 0 < a →
      F a n = if a ≤ n then p (n-a) - F (a+1) (n-a) else 0)
    (hg : ∀ a n : Nat, 0 < a →
      G a n = if 2*a ≤ n then p (n-2*a) - G (a+1) (n-2*a) else 0)
    (k n : Nat) (hk : 0 < k) (r : Nat) :
    bridgeRow p k n (r+1) = residue F G k n r + residue F G k n (r+1) := by
  have stepF := tail_step p F 1 (by simpa using hf)
  have stepG := tail_step p G 2 hg k n
  have x₁ := stepF (2*k-1) n r (by omega)
  have x₂ := stepF (2*k) n (r+1) (by omega)
  have y₁ := stepG r hk
  have y₂ := stepG (r+1) hk
  simp only [Nat.one_mul] at x₁ x₂
  simp only [bridgeRow, residue]
  rw [exp_both k _ hk, exp_shift k _ hk, exp_pair k _ hk] <;> omega

private theorem residue_zero (p : Nat → Int) (F G : Nat → Nat → Int)
    (hf : ∀ a n : Nat, 0 < a →
      F a n = if a ≤ n then p (n-a) - F (a+1) (n-a) else 0)
    (hg : ∀ a n : Nat, 0 < a →
      G a n = if 2*a ≤ n then p (n-2*a) - G (a+1) (n-2*a) else 0)
    (k n : Nat) (hk : 0 < k) :
    residue F G k n 0 = F (2*k-1) n + F (2*k) n - 2 * G k n := by
  have hx := tail_step p F 1 (by simpa using hf) (2*k) n 0 (by omega)
  have hy := tail_step p G 2 hg k n 0 hk
  simp [residue, thetaTail, bridgeCoeff, bridgeExp, bridgeTri] at hx hy ⊢
  omega

/-- Identity (1) for two partial-theta coefficient recurrences, valid for any
base coefficient sequence p. -/
theorem bridge (p : Nat → Int) (F G : Nat → Nat → Int)
    (hf : ∀ a n : Nat, 0 < a →
      F a n = if a ≤ n then p (n-a) - F (a+1) (n-a) else 0)
    (hg : ∀ a n : Nat, 0 < a →
      G a n = if 2*a ≤ n then p (n-2*a) - G (a+1) (n-2*a) else 0)
    (k n : Nat) (hk : 0 < k) :
    A p k n - B p k n = F (2*k-1) n + F (2*k) n - 2 * G k n := by
  have f0 : ∀ i, 0 < i → F i 0 = 0 :=
    fun i hi => (hf i 0 hi).trans (if_neg (by omega))
  have g0 : ∀ i, 0 < i → G i 0 = 0 :=
    fun i hi => (hg i 0 hi).trans (if_neg (by omega))
  have last : residue F G k n n = 0 := by
    simp [residue, tail_end F f0 1 (2*k-1) n n (by omega) (by omega) (by omega),
      tail_end F f0 1 (2*k) n (n+1) (by omega) (by omega) (by omega),
      tail_end G g0 2 k n n (by omega) hk (by omega),
      tail_end G g0 2 k n (n+1) (by omega) hk (by omega)]
  rw [A, B, telescope _ _ (row_residue p F G hf hg k n hk) n,
    residue_zero p F G hf hg k n hk, last]
  simp

/-- A coefficient is zero if the starting exponent already exceeds n. -/
theorem bridgeRow_vanish (p : Nat → Int) (k n r : Nat)
    (hn : n < bridgeExp (2*k-1) r) :
    bridgeRow p k n r = 0 := by
  simp (disch := omega) [bridgeRow, bridgeCoeff, if_neg]

/-- Terms with r > n cannot affect the coefficient, justifying the finite cut. -/
theorem bridgeRow_beyond (p : Nat → Int) (k n r : Nat)
    (hk : 0 < k) (hn : n < r) : bridgeRow p k n r = 0 :=
  bridgeRow_vanish p k n r (Nat.lt_of_lt_of_le hn
    (Nat.le_trans (Nat.le_mul_of_pos_left r (by omega)) (Nat.le_add_right _ _)))

private theorem small_sum (p : Nat → Int) (k n bit : Nat)
    (hn : n < 2*k-1) (m : Nat) :
    bridgeSum (bridgeRow p k n) bit m = 0 := by
  induction m with
  | zero => rfl
  | succ r ih =>
    have hrow : bridgeRow p k n (r+1) = 0 :=
      bridgeRow_vanish p k n (r+1) (Nat.lt_of_lt_of_le hn
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos r)) (Nat.le_add_right _ _)))
    simp [bridgeSum, ih, hrow]

/-- Both series vanish below their first possible degree. -/
theorem below (p : Nat → Int) (k n : Nat) (_hk : 0 < k)
    (hn : n < 2*k-1) : A p k n = 0 ∧ B p k n = 0 :=
  ⟨small_sum p k n 1 hn n, small_sum p k n 0 hn n⟩

end ACKO

import DK.Durfee

/-! Conversion of the two consecutive Durfee summands to the normalized product. -/
noncomputable section
namespace DK
open Finset

private lemma above {a b : ℕ} (h : a < b) : gauss a b = 0 := by
  induction a generalizing b with
  | zero => simp [gauss, Nat.ne_of_gt h]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [gauss, ih (show a < b+1 by omega), ih (show a < b by omega), mul_zero, zero_add]

private lemma minus_first (a b : ℕ) :
    minus a (b+1) = (1-q^a) * minus (a+1) b := by
  simp [minus, prod_range_succ', Nat.add_right_comm a 1, ← Nat.add_assoc, mul_comm]

private lemma minus_last (a b : ℕ) :
    minus a (b+1) = minus a b * (1-q^(a+b)) := by
  simp only [minus, prod_range_succ]

/-- Product form of the Gaussian coefficient, with denominators cleared. -/
theorem gauss_minus {a b : ℕ} (h : b ≤ a) :
    gauss a b * minus 1 b = minus (a+1-b) b := by
  induction a generalizing b with
  | zero => simp [Nat.eq_zero_of_le_zero h, gauss, minus]
  | succ a ih =>
    cases b with
    | zero => simp [gauss, minus]
    | succ b =>
      have hb : b ≤ a := by omega
      have h' : gauss a (b+1) * minus 1 (b+1) = minus (a-b) (b+1) := by
        rcases hb.eq_or_lt with rfl|hle
        · simp [above (Nat.lt_succ_self b), minus_first]
        · simpa only [Nat.add_sub_add_right] using ih (show b+1 ≤ a from hle)
      rw [gauss, add_mul, mul_assoc, h', minus_first, minus_last 1 b, ← mul_assoc (gauss _ _),
        ih hb, Nat.add_sub_add_right, minus_last, show a-b+1=a+1-b by omega,
        show a+1-b+b=a+1 by omega, Nat.add_comm 1 b]
      rw [show q^(a+1) = q^(b+1)*q^(a-b) by rw [← pow_add, show b+1+(a-b) = a+1 by omega]]
      ring

private lemma minus_add (a b c : ℕ) :
    minus a (b+c) = minus a b * minus (a+b) c := by
  simp only [minus, prod_range_add, Nat.add_assoc]

private lemma recip_add (a b c : ℕ) :
    recip a (b+c) = recip a b * recip (a+b) c := by
  simp only [recip, prod_range_add, Nat.add_assoc]

private lemma bottom (m l : ℕ) (hm : 1 ≤ m) :
    (1-q) * recip 1 (2*m+l) = recip 2 (m-1) * recip (m+1) m * recip (2*m+1) l := by
  have h₁ := recip_add 1 1 (m-1)
  rw [Nat.add_sub_of_le hm, show recip 1 1 = geom 1 by simp [recip]] at h₁
  have hg : (1-q)*geom 1 = 1 := by simpa using geom_cancel (a := 1) (by decide)
  rw [recip_add, Nat.add_comm 1 (2*m), two_mul, recip_add 1 m m,
    Nat.add_comm 1 m, h₁, ← mul_assoc, ← mul_assoc, ← mul_assoc, hg, one_mul]

/-- The choices l = 0 and l = 1 give the two terms after removing their q-powers. -/
private theorem block_part {n m : ℕ} (hm : 1 ≤ m) (h : m < n) (l : ℕ) :
    (1-q) * (gauss (n+m+l-1) (2*m+l) * recip n (m+l)) =
    B m m (n-1) * recip (2*m+1) l := by
  have h₁ := gauss_minus (a := n+m+l-1) (b := 2*m+l) (by omega)
  have h₂ := congrArg (· * recip 1 (2*m+l)) h₁
  simp only [mul_assoc, minus_cancel (by decide : 0 < 1), mul_one,
    show n+m+l-1+1-(2*m+l) = n-m by omega] at h₂
  have hs : minus (n-m) (2*m+l) = minus (n-m) m * minus n (m+l) := by
    simpa only [show m+(m+l) = 2*m+l by omega, Nat.sub_add_cancel h.le]
      using minus_add (n-m) m (m+l)
  rw [h₂, hs, mul_right_comm _ (recip _ _), mul_assoc (minus _ _),
    minus_cancel (by omega : 0 < n), mul_one, mul_left_comm, bottom m l hm, B,
    Nat.sub_add_cancel (by omega : 1 ≤ n)]
  simp only [mul_assoc]

/-- The normalization also covers m = n − 1, where the numerator starts at 1 − q. -/
theorem block_conv {n m : ℕ} (hm : 1 ≤ m) (h : m < n) :
    (1-q) * block n n m =
      q^(2*m*(n+m)) * B m m (n-1) * (1+q^(n+m)*geom (2*m+1)) := by
  unfold block
  rw [mul_add, mul_assoc (q^_), mul_assoc (q^_), mul_left_comm (1-q) (q^_), mul_left_comm (1-q) (q^_)]
  have h₀ := block_part hm h 0
  have h₁ := block_part hm h 1
  simp only [Nat.add_zero, Nat.add_sub_cancel] at h₀ h₁
  rw [h₀, h₁, add_mul (2*m) 1, one_mul, pow_add]
  simp [recip]
  ring

/-- The first block absorbs the correction term q. -/
theorem block_zero {n : ℕ} (hn : 0 < n) :
    (1-q)*block n n 0 + q = 1 + q^n := by
  have h₁ := gauss_minus (a := n) (b := 1) hn
  have hz (a : ℕ) : gauss a 0 = 1 := by cases a <;> simp [gauss]
  simp [block, hz, recip, minus] at h₁ ⊢
  rw [mul_add, mul_one, mul_comm (1-q) (_ * geom n), mul_right_comm _ (geom n),
    mul_assoc (q^n), h₁, mul_assoc (q^n), geom_cancel hn, mul_one]
  ring

end DK
end

import Codes

/-!
# Integer estimates for transferring normalized roots

A fixed rational gap, raised to a suitable positive power, absorbs the
factor 2^k in a comparison of counts. On odd orders a residual polynomial
factor occurs. It too can be absorbed, by a second factor of 2^k.
-/
namespace QueensGrowth.Root

variable {a b u v k m n : Nat}

private theorem bernoulli (p m : Nat) : p^m * (p+m) ≤ (p+1)^m * p := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      p^(m+1) * (p+(m+1)) = p^m * ((p+m+1)*p) := by
        rw [Nat.pow_succ, ← Nat.add_assoc]
        ac_rfl
      _ ≤ p^m * ((p+m)*(p+1)) := by
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega
      _ = (p^m * (p+m)) * (p+1) := by ac_rfl
      _ ≤ (p+1)^m * p * (p+1) := Nat.mul_le_mul_right _ ih
      _ = (p+1)^(m+1) * p := by rw [Nat.pow_succ]; ac_rfl

private theorem double_gap {p q : Nat} (hp : 0 < p) (gap : p < q) :
    2 * p^p ≤ q^p := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    2*p^p*p = p^p * (p+p) := by rw [← Nat.two_mul]; ac_rfl
    _ ≤ (p+1)^p * p := bernoulli _ _
    _ ≤ q^p * p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left gap _)

/-- Amplify the gap a/b < u/v. Here m = a*v works uniformly in k and n. -/
theorem amplify (hp : 0 < a*v) (gap : a*v < u*b) (k n : Nat) :
    (2^k)^2 * ((a*n)^k * v^k)^(4*(a*v)) ≤ (b^k * (u*n)^k)^(4*(a*v)) := by
  have e : k*(4*(a*v)) = (a*v)*(4*k) := by ac_rfl
  rw [← Nat.pow_mul, ← Nat.mul_pow (a*n), ← Nat.mul_pow b, ← Nat.pow_mul,
    ← Nat.pow_mul, e, Nat.mul_right_comm a n v, Nat.mul_left_comm b u n,
    Nat.mul_comm b n, ← Nat.mul_assoc u n b, Nat.mul_right_comm u n b,
    Nat.mul_pow (a*v), Nat.mul_pow (u*b), ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ 2^(4*k) * (a*v)^((a*v)*(4*k)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by
      rw [Nat.pow_mul (a*v),Nat.pow_mul (u*b),← Nat.mul_pow]
      exact Nat.pow_le_pow_left (double_gap hp gap) _

private theorem square_exp (d : Nat) (hd : 4 ≤ d) : d*d ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : d = 3
    · subst d
      decide
    have := ih (by omega)
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    have := Nat.mul_le_mul_right d (show 3 ≤ d by omega)
    omega

/-- For fixed a,m the extra factor from n = 4k+1 costs at most 2^k. -/
theorem poly_exp (a : Nat) (hm : 0 < m) (hn : n ≤ 5*k)
    (hk : (10*a*m+4)*m ≤ k) : (a*n)^m ≤ 2^k := by
  let d := k/m
  have hd : 10*a*m+4 ≤ d := (Nat.le_div_iff_mul_le hm).mpr hk
  have hdk : k ≤ m*(2*d) := by
    have rem := Nat.mod_lt k hm
    have eq : m*d+k%m = k := Nat.div_add_mod k m
    have h := Nat.le_mul_of_pos_right m (show 0 < d by omega)
    rw [Nat.mul_left_comm]
    omega
  have h : a*n ≤ d*d := by
    calc
      _ ≤ a*(5*(m*(2*d))) := Nat.mul_le_mul_left _ (Nat.le_trans hn (Nat.mul_le_mul_left _ hdk))
      _ = (10*a*m)*d := by rw [show (10:Nat) = 5*2 by rfl]; ac_rfl
      _ ≤ d*d := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ (2^d)^m := Nat.pow_le_pow_left (Nat.le_trans h (square_exp d (by omega))) _
    _ ≤ 2^k := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k m)

variable {K A Q x y : Nat}

theorem from_lower (hm : 0 < m) (hk : 0 < K) (hv : 0 < v)
    (gap : K^2 * (x*v)^(4*m) ≤ (y*u)^(4*m))
    (test : u^4 ≤ v^4 * Q)
    (rate : Q^m ≤ K * (A^4)^m) : x ≤ y*A := by
  have t : u^(4*m) ≤ v^(4*m) * (K * A^(4*m)) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
    apply Nat.le_trans (Nat.pow_le_pow_left test m)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ rate
  apply le_pow_cancel (d := 4*m) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hk (Nat.pow_pos (n := 4*m) hv))
  calc
    x^(4*m) * (K * v^(4*m)) = K * (x*v)^(4*m) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ K^2 * (x*v)^(4*m) := Nat.mul_le_mul_right _ (by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ hk)
    _ ≤ (y*u)^(4*m) := gap
    _ ≤ y^(4*m) * (v^(4*m) * (K * A^(4*m))) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ t
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

theorem from_upper {z : Nat} (hm : 0 < m) (hy : 0 < y)
    (gap : K^2 * (x*v)^(4*m) ≤ (y*u)^(4*m))
    (test : y^4 * Q ≤ x^4 * z) (small : z^m ≤ K)
    (rate : (A^4)^m ≤ K * Q^m) : v*A ≤ u := by
  have t : y^(4*m) * Q^m ≤ x^(4*m) * K := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    apply Nat.le_trans (Nat.pow_le_pow_left test m)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ small
  apply le_pow_cancel (d := 4*m) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 4*m) hy)
  calc
    (v*A)^(4*m) * y^(4*m) = v^(4*m) * (y^(4*m) * (A^4)^m) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      ac_rfl
    _ ≤ v^(4*m) * (y^(4*m) * (K * Q^m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ rate)
    _ = v^(4*m) * K * (y^(4*m) * Q^m) := by ac_rfl
    _ ≤ v^(4*m) * K * (x^(4*m)*K) := Nat.mul_le_mul_left _ t
    _ = K^2 * (x*v)^(4*m) := by rw [Nat.pow_two,Nat.mul_pow]; ac_rfl
    _ ≤ (y*u)^(4*m) := gap
    _ = _ := by rw [Nat.mul_pow,Nat.mul_comm]

end QueensGrowth.Root

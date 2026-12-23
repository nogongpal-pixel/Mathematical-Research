import KS.ProdBase

/-!
A finite proof of Gauss's theta product by telescoping.
The summand at k is (-1)^k q^(k²) times
(q;q)_n² / ((q;q)_(n-k) (q;q)_(n+k)).
-/
namespace KS.Jacobi
open PowerSeries Finset
noncomputable section

def w (n : ℕ) : ℕ → Series
  | 0 => 1
  | k+1 => w n k * (1-q^(n-k)) * geo (n+k+1)

theorem w_rec (n k : ℕ) :
    w n (k+1) * (1-q^(n+k+1)) = w n k * (1-q^(n-k)) := by
  rw [w, mul_assoc, mul_comm (geo _), geo_mul (by omega), mul_one]

theorem w_zero (n : ℕ) : w n (n+1) = 0 := by simp [w]

theorem w_step (n k : ℕ) :
    w (n+1) k * (1-q^(n+1-k)) * (1-q^(n+1+k)) =
    w n k * (1-q^(n+1))^2 := by
  induction k with
  | zero => simp [w, pow_two]
  | succ k ih =>
    rw [show n+1+(k+1)=n+1+k+1 by omega, show n+1-(k+1)=n-k by omega,
      mul_right_comm, w_rec]
    rw [w]
    have hv := geo_mul (j:=n+1+k) (by omega)
    rw [show n+k+1=n+1+k by omega]
    linear_combination (1-q^(n-k)) * (geo (n+1+k)) * ih -
      w (n+1) k * (1-q^(n+1-k)) * (1-q^(n-k)) * hv

def t (n k : ℕ) := (-1:Series)^k * q^(k^2) * w n k
def g (n k : ℕ) := q^(n-k) * t n k * (1-q^(n+k))

theorem g_rec (n k : ℕ) (h : k ≤ n) :
    g n (k+1) = -(q^(n+k) * t n k * (1-q^(n-k))) := by
  by_cases ht : k = n
  · simp [ht, g, t, w_zero]
  · rw [g, t, show n+(k+1)=n+k+1 by omega, mul_assoc _ _ (1-q^_),
      mul_assoc _ _ (1-q^_), w_rec, negpow, t]
    have e : q^(n-(k+1)) * q^((k+1)^2) = q^(n+k) * q^(k^2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      rw [show (k+1)^2=k^2+2*k+1 by ring]
      omega
    linear_combination -((-1:Series)^k) * w n k * (1-q^(n-k)) * e

theorem telescope (n k : ℕ) (h : k ≤ n+1) :
    (1-q^(n+1)) * (1+q^(n+1)) * t (n+1) k - (1-q^(n+1))^2 * t n k =
    g (n+1) k - g (n+1) (k+1) := by
  rw [g_rec (n+1) k h, g, t, t]
  have e : q^(n+1-k) * q^(n+1+k) = (q^(n+1))^2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  linear_combination ((-1:Series)^k * q^(k^2)) * w_step n k +
    ((-1:Series)^k * q^(k^2)) * w (n+1) k * e

def thetaSum (n : ℕ) := ∑ k ∈ range (n+1), t n k

lemma step_aux (n : ℕ) :
    (1-q^(n+1)) * (1+q^(n+1)) * thetaSum (n+1) - (1-q^(n+1))^2 * thetaSum n =
      q^(n+1) * (1-q^(n+1)) := by
  have H : (∑ k ∈ range (n+1+1), t n k) = thetaSum n := by
    rw [sum_range_succ, show t n (n+1) = 0 by simp [t, w_zero], add_zero]
    rfl
  rw [← H, thetaSum, mul_sum, mul_sum, ← sum_sub_distrib]
  convert (sum_congr (s₂ := range (n+1+1)) rfl
      (fun k hk => telescope n k (by have := mem_range.mp hk; omega))).trans
    (sum_range_sub' (g (n+1)) (n+1+1)) using 1
  simp [g,t,w]

def plusGeo (j : ℕ) := (1-q^j) * geo (2*j)

theorem plusGeo_mul {j : ℕ} (hj : 0 < j) :
    (1+q^j) * plusGeo j = 1 := by
  rw [plusGeo, ← mul_assoc, show (1+q^j)*(1-q^j)=1-q^(2*j) by
    rw [mul_comm 2, pow_mul]; ring, geo_mul (by omega)]

def thetaFactor (j : ℕ) := (1-q^j) * plusGeo j

theorem finite_gauss (n : ℕ) :
    (∏ i ∈ range n, thetaFactor (i+1)) = 2 * thetaSum n - 1 := by
  induction n with
  | zero => simp [thetaSum, t, w]; ring
  | succ n ih =>
    rw [prod_range_succ, ih, thetaFactor, plusGeo]
    have e : (1-q^(2*(n+1))) * (2 * thetaSum (n+1) - 1) =
        (1-q^(n+1))^2 * (2 * thetaSum n - 1) := by
      rw [mul_comm 2, pow_mul]
      linear_combination 2 * step_aux n
    linear_combination -(geo (2*(n+1))) * e +
      (2 * thetaSum (n+1) - 1) * geo_mul (j:=2*(n+1)) (by omega)

theorem w_one (n k d : ℕ) (h : d+k ≤ n) : Agree d (w n k) 1 := by
  induction k with
  | zero => exact Agree.refl 1
  | succ k ih =>
    rw [w]
    have hw := ih (by omega)
    have h1 := factor_one (i:=d) (j:=n-k) (by omega)
    have h2 := geo_one (i:=d) (j:=n+k+1) (by omega)
    simpa only [mul_one] using (hw.mul h1).mul h2

theorem coeff_t (n k m : ℕ) (hm : m ≤ n) :
    cf m (t n k) = if m=k^2 then (-1:ℤ)^k else 0 := by
  have hc : (-1:Series)^k = PowerSeries.C ((-1:ℤ)^k) := by simp
  rw [t, hc, mul_assoc, cf, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : k^2 ≤ m
  · have hk := Nat.le_self_pow (n:=2) (by decide) k
    have hw := w_one n k (m-k^2) (by omega) (m-k^2) (le_refl _)
    rw [if_pos h, ← cf, hw, cf, coeff_one]
    split_ifs <;> omega
  · simp [h, show m ≠ k^2 by omega]

theorem sign_eq (k : ℕ) : (-1:ℤ)^k = (-1:ℤ)^(k^2) := by
  rcases Nat.even_or_odd k with hk|hk
  · rw [hk.neg_one_pow, ((Nat.even_pow' (n:=2) (by decide)).mpr hk).neg_one_pow]
  · rw [hk.neg_one_pow, (hk.pow).neg_one_pow]

theorem theta_agree (n : ℕ) :
    Agree n (∏ i ∈ range n, thetaFactor (i+1)) (1+2*A) := by
  intro m hm
  have hs : cf m (thetaSum n) =
      if m=m.sqrt^2 then (-1:ℤ)^m else 0 := by
    rw [thetaSum, cf, map_sum, sum_eq_single_of_mem m.sqrt
      (mem_range.mpr (by have := Nat.sqrt_le_self m; omega))]
    · rw [← cf, coeff_t n m.sqrt m hm, sign_eq]
      split_ifs with h
      · rw [h.symm]
      · rfl
    · intro k _ hk
      rw [← cf, coeff_t n k m hm, if_neg]
      exact fun h => hk (by rw [h,Nat.sqrt_eq'])
  rw [finite_gauss, two_mul, two_mul, cf, cf, map_sub, map_add, map_add,
    map_add, ← cf, hs, coeff_one, A, coeff_mk, a, KS.sq]
  by_cases h0 : m = 0
  · simp [h0]
  · split_ifs <;> omega

end
end KS.Jacobi

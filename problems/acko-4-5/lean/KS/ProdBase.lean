import KS.Basic

/-!
Power series, geometric factors and agreement to finite order.
All products used below are defined by stabilized coefficients.
-/
namespace KS
noncomputable section
namespace Jacobi
open PowerSeries Finset
abbrev q := (X : Series)

def geo (j : ℕ) : Series := mk fun n => if j ∣ n then 1 else 0

theorem geo_mul {j : ℕ} (hj : 0 < j) : (1 - q^j) * geo j = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_one, coeff_X_pow_mul']
  split_ifs with h1 h2 h3
  all_goals try omega
  all_goals simp only [geo, coeff_mk]
  · simp only [Nat.dvd_sub_iff_left h1 (dvd_refl j), sub_self]
  · simp [h3]
  · simp [show ¬j ∣ n from fun h => h1 (Nat.le_of_dvd (by omega) h)]

/-- Agreement modulo q^(n+1). -/
def Agree (n : ℕ) (f g : Series) : Prop := ∀ i ≤ n, cf i f = cf i g

namespace Agree

variable {n : ℕ} {f g u v : Series}

theorem refl (f : Series) : Agree n f f := fun _ _ => rfl

theorem mul (h : Agree n f g) (t : Agree n u v) : Agree n (f*u) (g*v) := by
  intro i hi
  rw [cf, cf, coeff_mul, coeff_mul]
  refine sum_congr rfl fun j hj => congrArg₂ (· * ·) (h _ ?_) (t _ ?_)
  all_goals rw [mem_antidiagonal] at hj; omega

theorem pow (h : Agree n f g) (k : ℕ) : Agree n (f^k) (g^k) := by
  induction k with
  | zero => simpa only [pow_zero] using (refl (n:=n) (1 : Series))
  | succ k ih => simpa only [pow_succ] using ih.mul h

end Agree
theorem geo_one {i j : ℕ} (h : i < j) : Agree i (geo j) 1 := by
  intro n hn
  by_cases h0 : n = 0
  · simp [geo,h0,cf]
  · simp [geo, cf, coeff_one, h0, show ¬j ∣ n from fun hd => by
      have := Nat.le_of_dvd (show 0 < n by omega) hd
      omega]

theorem factor_one {i j : ℕ} (h : i < j) : Agree i (1-q^j) 1 := by
  intro n hn
  simp [cf, q, coeff_X_pow, show n ≠ j by omega]

theorem negpow {k : ℕ} : (-1:Series)^(k+1) = -((-1:Series)^k) := by simp [pow_succ]

end Jacobi
end
end KS

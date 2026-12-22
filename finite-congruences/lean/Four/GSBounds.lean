import Four.GSDefs

/-! Divisibility by d gives the lower bound at both signed shifts. -/
namespace Four.GS
variable {n d : ℕ}

lemma plus_bound (h : (d:ℤ) ∣ 2*n+1) : (d:ℤ)-1 ≤ 2*n := by
  have hh := Int.le_of_dvd (by omega : (0:ℤ) < 2*n+1) h
  omega

lemma minus_bound (hn : 1 < n) (h : (d:ℤ) ∣ 2*n+(-1)) : (d:ℤ)-(-1) ≤ 2*n := by
  have hh := Int.le_of_dvd (by omega : (0:ℤ) < 2*n+(-1)) h
  omega

end Four.GS

import Major

open QProof.Tail PowerSeries Finset
namespace DK72.Major
noncomputable section
theorem factorization (m n : ℕ) (hn : 0 < n) (x : ℝ) :
    A n (2*n*x) m = (2*(n:ℝ))^m / m.factorial *
      ∑ s ∈ range (m+1), (m.choose s : ℝ) * B n s / (2*(n:ℝ))^s * x^(m-s) := by
  rw [A, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (R n) * coeff j (E (2*n*x))), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [R, E, coeff_mk, mul_pow (2*(n:ℝ)) x]
  have eq : (2*(n:ℝ))^m = (2*(n:ℝ))^(m-i) * (2*(n:ℝ))^i :=
    by rw [← pow_add, Nat.sub_add_cancel le]
  have hp := Nat.choose_pos le
  rw [eq, ← Nat.choose_mul_factorial_mul_factorial le, Nat.cast_mul, Nat.cast_mul]
  field_simp

end
end DK72.Major

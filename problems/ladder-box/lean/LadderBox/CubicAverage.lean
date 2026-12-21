import LadderBox.BulkAverage
import LadderBox.Assembly

/-! # Averaging the cubic term of the Gamma factors -/

noncomputable section
namespace LadderBox.Sector

private theorem denominator_ne_zero (n : ℕ) : 2*(n:ℝ)-1 ≠ 0 := by
  cases n with
  | zero => norm_num
  | succ m => push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Expressing the unsorted count dependence via B = 2 min(k,p) - n
allows the three conditional moment formulas to be applied at once. -/
theorem average_G₃ (n : ℕ) (L : ℝ) :
    average n (fun k p => G₃ n (min k p) L) =
      Assembly.cubicBulk n ((n:ℝ)^2*tieMass n/(2*(2*n-1))) L (zetaNat 2) (zetaNat 3) := by
  let a := (n:ℝ)^3*zetaNat 3/3
  let b := (3*(n:ℝ)^2-1)*zetaNat 3/3 + ((n:ℝ)^2+n)*zetaNat 2*L/2
  let c := n*zetaNat 3 + n*zetaNat 2*L
  let d := zetaNat 3/3 + zetaNat 2*L/2 + L^3/6
  have h (k : ℕ) : G₃ n k L = poly3 a b c d (2*(k:ℝ)-n) := by
    unfold G₃ poly3 a b c d
    ring
  have hd := denominator_ne_zero n
  apply mul_left_cancel₀ hd
  simp only [h, average_poly3]
  unfold Assembly.cubicBulk a b c d
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  · field_simp
    ring

/-- After subtracting the scalar boundary expression in Section 6, the
mean cubic term is precisely the expression in (1). -/
theorem cubic_A6 {n : ℕ} (hn : 0 < n) (L H : ℝ) :
    let U := (n:ℝ)^2*tieMass n/(2*(2*n-1))
    average n (fun k p => G₃ n (min k p) L) -
      2*Assembly.boundary n (tieMass n) U L H (zetaNat 2) (zetaNat 3) =
      Assembly.orderThree n U L H (zetaNat 2) (zetaNat 3) := by
  rw [average_G₃]
  exact Assembly.assemble_cubic n (tieMass n) L H (zetaNat 2) (zetaNat 3)
    (Nat.cast_ne_zero.mpr hn.ne') (denominator_ne_zero n)

end LadderBox.Sector
end

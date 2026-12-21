import Four.W4Doubling
import Four.W4Stuff
import Four.W4Tri

/-! # The two weight-two factors
We use short combinations of the elementary identities, so no
matrix-rank assumption is needed for the operator formula. -/
namespace Four.WeightFour
variable {p : ℕ} [Fact p.Prime]

/-- Half the weight-two factor at 1. -/
theorem factor_one (hp : 5 < p) :
    (H2 p 1 1 0 0 + H2 p 1 1 0 2) + (H2 p 1 1 1 0 + H2 p 1 1 1 2) +
    (H2 p 1 1 2 0 + H2 p 1 1 2 2) + (H2 p 1 1 3 0 + H2 p 1 1 3 2) =
      8*(H1 p 1 1)^2 := by
  have p00 := stuffle2 hp 1 1 0 0 (by decide) (by decide)
  have p20 := stuffle2 hp 1 1 2 0 (by decide) (by decide)
  have p22 := stuffle2 hp 1 1 2 2 (by decide) (by decide)
  have t11 := triangle_11 hp 1 1 (by decide) (by decide)
  have t13 := triangle_11 hp 1 3 (by decide) (by decide)
  have t33 := triangle_11 hp 3 3 (by decide) (by decide)
  norm_num [single_1_0 hp, single_1_2 hp, single_2_0 hp, single_2_2 hp] at p00 p20 p22
  norm_num at t11 t13 t33
  have hv₂ : (2:ZMod p) ≠ 0 := Depth.nz hp (n:=2) (by decide) (by decide)
  have hv₃ : (3:ZMod p) ≠ 0 := Depth.nz hp (n:=3) (by decide) (by decide)
  apply mul_left_cancel₀ (mul_ne_zero hv₂ hv₃)
  linear_combination -3*p00 - 2*t11 - 3*t13 - 6*p20 - 3*p22 - 3*t33

/-- Half the real component of the weight-two factor at ζ. -/
theorem factor_real (hp : 5 < p) :
    (H2 p 1 1 0 0 + H2 p 1 1 0 2) - (H2 p 1 1 2 0 + H2 p 1 1 2 2) =
      6*(H1 p 1 1)^2 + B p := by
  have t03 := triangle_11 hp 0 3 (by decide) (by decide)
  have r11 := reflect2 hp 1 1 1 1 (by decide) (by decide)
  have d11 := doubling hp 1 1 1 1 (by decide) (by decide)
  have p20 := stuffle2 hp 1 1 2 0 (by decide) (by decide)
  have t20 := triangle_11 hp 2 0 (by decide) (by decide)
  have p30 := stuffle2 hp 1 1 3 0 (by decide) (by decide)
  have p31 := stuffle2 hp 1 1 3 1 (by decide) (by decide)
  have p32 := stuffle2 hp 1 1 3 2 (by decide) (by decide)
  have p33 := stuffle2 hp 1 1 3 3 (by decide) (by decide)
  have t33 := triangle_11 hp 3 3 (by decide) (by decide)
  norm_num [single_1_0 hp, single_1_2 hp, single_1_3 hp, single_2_3 hp] at d11 p20 p30 p31 p32 p33
  norm_num at t03 r11 t20 t33
  linear_combination -t03 - r11 + d11 + p20 - 2*t20 + p30 + p31 + 2*p32 - p33 - t33

/-- Half the imaginary component of the weight-two factor at ζ. -/
theorem factor_im (hp : 5 < p) :
    (H2 p 1 1 3 0 + H2 p 1 1 3 2) - (H2 p 1 1 1 0 + H2 p 1 1 1 2) = B p := by
  have t01 := triangle_11 hp 0 1 (by decide) (by decide)
  have p10 := stuffle2 hp 1 1 1 0 (by decide) (by decide)
  have p11 := stuffle2 hp 1 1 1 1 (by decide) (by decide)
  have p20 := stuffle2 hp 1 1 2 0 (by decide) (by decide)
  have p21 := stuffle2 hp 1 1 2 1 (by decide) (by decide)
  have t22 := triangle_11 hp 2 2 (by decide) (by decide)
  have t31 := triangle_11 hp 3 1 (by decide) (by decide)
  norm_num [single_1_0 hp, single_1_2 hp, single_2_1 hp] at p10 p11 p20 p21
  norm_num at t01 t22 t31
  linear_combination -2*t01 + 2*p10 + p11 + 2*p20 + p21 - t22 - t31

end Four.WeightFour

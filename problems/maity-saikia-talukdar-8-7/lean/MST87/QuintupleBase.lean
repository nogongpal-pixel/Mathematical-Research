import MST87.Euler
namespace MST87
noncomputable section
open PowerSeries Finset

def H (A B : ℕ) : PS := mk fun n =>
  ∑ z ∈ Finset.Icc (-(n:ℤ)-1) (n+1), if n=Euler.e A B z then (-1:ℤ)^z.natAbs else 0

theorem coeff_H (A B n : ℕ) : coeff n (H A B) =
    ∑ z ∈ Finset.Icc (-(n:ℤ)-1) (n+1), if n=Euler.e A B z then (-1:ℤ)^z.natAbs else 0 :=
  coeff_mk _ _

end
end MST87


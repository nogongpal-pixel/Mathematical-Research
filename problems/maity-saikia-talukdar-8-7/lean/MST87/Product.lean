import MST87.Reduction
import MST87.Series

/-! The eta family in the analytic criterion is defined by its coefficients.
A product cut off at n factors per index is sufficient at degree n.
-/
namespace MST87
noncomputable section
open PowerSeries

def quotient (v : Powers) (n : ℕ) : PS :=
  f n 1 ^ v.a * f n 3 ^ v.b * f n 12 ^ v.c *
    invOfUnit (f n 2 ^ v.d * f n 4 ^ v.e * f n 6 ^ v.f) 1

def etaCoeff (v : Powers) (n : ℕ) : ℤ := coeff n (quotient v n)

theorem quotient_eq (n : ℕ) : quotient exponents n = A n := by
  simp only [quotient, exponents, A, pow_one]

theorem eta_compare (n : ℕ) :
    etaCoeff exponents n ≡ coeff n (J n) [ZMOD 512] :=
  show coeff n (quotient exponents n) ≡ coeff n (J n) [ZMOD 512] from
    (quotient_eq n).symm ▸ correction n n

/-- A consequence about the eta quotient J that does not need the
overpartition dissection. The remaining theorem parameter is analytic. -/
theorem J_reduction (radu : FiniteCriterion etaCoeff) :
    (∀ j, Selected j → ∀ n : ℕ,
      coeff (882*n+j) (J (882*n+j)) ≡ 0 [ZMOD 512]) ↔
    (∀ j, Selected j → ∀ n : ℕ, n ≤ 4079 →
      coeff (882*n+j) (J (882*n+j)) ≡ 0 [ZMOD 512]) :=
  ⟨fun h j hj n _ => h j hj n,
    fun h j hj n => (eta_compare _).symm.trans
      (radu exponents 882 341 6 255 341 512 parameters scaled_nonneg
        ((member_iff 341).mpr (Or.inl rfl))
        (fun i hi => orbit_min.2 i ((orbit_criterion i).mp hi))
        (by decide)
        (fun i hi k hk =>
          (eta_compare _).trans (h i ((member_iff i).mp hi) k ((bound_exact k).mp hk)))
        j ((member_iff j).mpr hj) n)⟩

end
end MST87

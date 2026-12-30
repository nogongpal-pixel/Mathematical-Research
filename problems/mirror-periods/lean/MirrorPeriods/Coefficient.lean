module

public import MirrorPeriods.Fano
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Tactic.Ring

/-!
# A negative coefficient of the naive mirror map and its logarithm

We embed the kernel-monoid series by extending coefficients by zero to
the ordinary multivariate formal power series ring in all seven variables.
-/

@[expose] public section
noncomputable section
open MvPowerSeries
namespace MirrorPeriods.BS

abbrev Exponent := Index →₀ ℕ
abbrev Series := MvPowerSeries Index ℚ

def V (k : Exponent) : Lattice := ∑ i, (k i : ℤ) • v i

/-- Multinomial for a two-entry row. The last row has multinomial one. -/
def comb (a b : ℕ) : ℚ :=
  ((a + b).factorial : ℚ) / ((a.factorial : ℚ) * b.factorial)

def φ₀ : Series := fun k =>
  if V k = 0 then comb (k 0) (k 1) * comb (k 2) (k 3) * comb (k 4) (k 5) else 0

def φ₃₁ : Series := fun k => coeff k φ₀ * (harmonic (k 4 + k 5) - harmonic (k 4))

def logNaive : Series := φ₃₁ * φ₀⁻¹

def indexOf (k : Index → ℕ) : Exponent := Finsupp.equivFunOnFinite.symm k

def m : Exponent := indexOf ![1,1,1,1,1,1,1]

def a : Exponent := indexOf ![1,1,0,0,1,0,1]
def b : Exponent := indexOf ![0,0,1,1,0,1,0]
def c : Exponent := indexOf ![0,0,1,1,1,0,1]
def d : Exponent := indexOf ![1,1,0,0,0,1,0]

theorem kernel_iff (k : Exponent) :
    V k = 0 ↔ k 0 = k 1 ∧ k 2 = k 3 ∧ k 0 + k 3 = k 4 + k 5 ∧ k 4 = k 6 := by
  simp [V, v, funext_iff, Fin.forall_fin_succ, Fin.sum_univ_succ]
  omega

private theorem contributing_pairs {x y : Exponent} (h : x + y = m) (hv : V x = 0)
    (hp : x 5 ≠ 0) :
    (x, y) ∈ ({(m, 0), (b, a), (d, c)} : Finset (Exponent × Exponent)) := by
  rw [kernel_iff] at hv
  simp [Finsupp.ext_iff, Fin.forall_fin_succ, m, a, b, c, d, indexOf] at h ⊢
  by_cases hx : x 0 = 0
  · exact .inr (.inl (by grind (splits := 20)))
  by_cases hy : x 3 = 0
  · exact .inr (.inr (by grind (splits := 20)))
  · exact .inl (by grind (splits := 20))

theorem convolution (g : Series) : coeff m (φ₃₁ * g) =
    4 * coeff 0 g + 2 * coeff a g + 2 * coeff c g := by
  let S : Finset (Exponent × Exponent) := {(m, 0), (b, a), (d, c)}
  have sub : S ⊆ Finset.antidiagonal m := by
    simp [S, Finset.insert_subset_iff, Finset.mem_antidiagonal, Finsupp.ext_iff,
      Fin.forall_fin_succ, m, a, b, c, d, indexOf]
  have sparse : ∀ p ∈ Finset.antidiagonal m, p ∉ S → coeff p.1 φ₃₁ * coeff p.2 g = 0 := by
    rintro ⟨x,y⟩ hp hS
    by_cases h : V x = 0
    · have hz : x 5 = 0 := by
        exact of_not_not fun hn => hS (contributing_pairs (Finset.mem_antidiagonal.mp hp) h hn)
      simp [coeff_apply, φ₃₁, hz]
    · simp [coeff_apply, φ₃₁, φ₀, h]
  rw [coeff_mul, ← Finset.sum_subset sub sparse]
  norm_num [S, Finset.sum_insert, Prod.mk.injEq, Finsupp.ext_iff, Fin.forall_fin_succ,
    m, b, a, c, d, indexOf, φ₃₁, φ₀, coeff_apply, kernel_iff, comb, Nat.factorial,
    harmonic, Finset.sum_range_succ, add_assoc]


theorem constant_term : constantCoeff φ₀ = 1 := by
  norm_num [← coeff_zero_eq_constantCoeff_apply, coeff_apply, φ₀, kernel_iff, comb]

private theorem atom_pairs {k x y : Exponent} (hk : V k = 0) (hk' : k 4 + k 5 = 1)
    (hs : x + y = k) (hx : V x = 0) :
    x = 0 ∨ y = 0 := by
  simp [kernel_iff, Finsupp.ext_iff, Fin.forall_fin_succ] at hk hx hs ⊢
  grind (splits := 20)

theorem inverse_atom {k : Exponent} (hk : V k = 0) (hk' : k 4 + k 5 = 1) :
    coeff k (φ₀⁻¹) = -coeff k φ₀ := by
  have h := congrArg (coeff k) (MvPowerSeries.mul_inv_cancel φ₀ (constant_term ▸ one_ne_zero))
  have hn : k ≠ 0 := fun he => by simp [he] at hk'
  let S : Finset (Exponent × Exponent) := {(0, k), (k, 0)}
  have sub : S ⊆ Finset.antidiagonal k := by simp [S, Finset.insert_subset_iff]
  have sparse : ∀ p ∈ Finset.antidiagonal k, p ∉ S → coeff p.1 φ₀ * coeff p.2 (φ₀⁻¹) = 0 := by
    rintro ⟨x, y⟩ hp hS
    have hs : x + y = k := Finset.mem_antidiagonal.mp hp
    have hx : V x ≠ 0 := fun he => hS (by
      rcases atom_pairs hk hk' hs he with rfl | rfl
      all_goals simp [S, ← hs])
    simp [coeff_apply, φ₀, hx]
  rw [coeff_mul, ← Finset.sum_subset sub sparse] at h
  simp [S, hn, hn.symm, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, constant_term,
    coeff_one] at h
  exact eq_neg_of_add_eq_zero_left h

theorem inverse_data :
    coeff 0 (φ₀⁻¹) = 1 ∧ coeff a (φ₀⁻¹) = -2 ∧ coeff c (φ₀⁻¹) = -2 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, constant_term,
    inverse_atom (k := a), inverse_atom (k := c)]
  all_goals norm_num [a, c, indexOf, coeff_apply, φ₀, kernel_iff, comb, Nat.factorial]

theorem log_coefficient : coeff m logNaive = -4 := by
  rw [logNaive, convolution, inverse_data.1, inverse_data.2.1, inverse_data.2.2]
  norm_num

theorem in_kernel : V m = 0 := by
  simp [kernel_iff, m, indexOf]

/-- Both Assumption 1.1 and the Fano condition hold, but Conjecture A(2) fails. -/
theorem counterexample_A2 :
    (∀ x : Lattice, ∃ k : Index → ℤ, ∑ i, k i • v i = x) ∧
    IsFano delta ∧ V m = 0 ∧ coeff m (φ₃₁ * φ₀⁻¹) = -4 :=
  ⟨spans, fano, in_kernel, log_coefficient⟩

end MirrorPeriods.BS

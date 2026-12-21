import Four.WeightMobius
import Four.W4Base

/-! Coefficient functions of truncated polynomials used for the weight-four transform. -/
noncomputable section
namespace Four.WeightFour
open Finset Polynomial
variable {K : Type*} [Field K]

def seed (n : ℕ) : K := if n = 0 then 1 else 0

def op (a : K) (f : ℕ → K) (n : ℕ) : K :=
  (a^n)⁻¹ * (∑ j ∈ range n, f j * a^j) / (n:K)

def kk (f : ℕ → K) (n : ℕ) : K := f n / (n:K)

def jj (f : ℕ → K) := op 1 f - op (-1) f

def pt (p : ℕ) (f : ℕ → K) (z : K) : K := ∑ k ∈ range p, f k * z^k

def starP (p : ℕ) (f : ℕ → K) : K[X] :=
  ∑ k ∈ range p, Polynomial.C (f k) * Weight.kernel K p k

def tr (p : ℕ) (f : ℕ → K) (n : ℕ) := (starP p f).coeff n

def Agree (p : ℕ) (f g : ℕ → K) : Prop := ∀ n < p, f n = g n

end Four.WeightFour
end

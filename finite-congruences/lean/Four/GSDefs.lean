import Four.GSParams
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

namespace Four.GS
noncomputable section
open Finset Polynomial

abbrev F := RatFunc ℚ
def q : F := algebraMap ℚ[X] F X

/-- The upper index in the paper is b−1. Signed powers allow negative r. -/
def qSum (d D : ℕ) (r : ℤ) (b : ℕ) : F :=
  ∑ k ∈ range b, (1 - q^(2*(d:ℤ)*k + r)) / (1-q) * (q^d)^(D*k) *
    (∏ j ∈ range k, (1-q^(r+(d:ℤ)*j))/(1-q^(d*(j+1))))^d

def ordinarySum (d : ℕ) (r : ℤ) (b : ℕ) : ℚ :=
  ∑ k ∈ range b, (2*(d:ℚ)*k + r) *
    (∏ j ∈ range k, ((r:ℚ)+d*j)/((d:ℚ)*(j+1)))^d

def intRat (A : ℤ[X]) : F := algebraMap ℚ[X] F (A.map (Int.castRingHom ℚ))

def PairAtOne (n : ℕ) (f : F) (z : ℚ) : Prop :=
  ∃ A B : ℤ[X], ¬ (n:ℤ) ∣ B.eval 1 ∧ f * intRat B = intRat A ∧
    z * (↑(B.eval 1) : ℚ) = (↑(A.eval 1) : ℚ)

end
end Four.GS

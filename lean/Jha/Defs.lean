import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

/-! Rational Wilf–Zeilberger pair. Throughout, n = t − 1 and w = z + 1. -/
namespace Jha
noncomputable section

def Q (t : ℂ) : ℂ := 566*t^2 - 445*t + 89
def P (t z : ℂ) : ℂ :=
  (205*t^2 - 160*t + 32)*z^2*(z+4*t) +
  t^2*(1145*t^2 - 895*t + 179)*z + t^3 * Q t
def D (n : ℕ) : ℂ := (4*(n:ℂ)+2)^5
def R (n : ℕ) (w : ℂ) : ℂ :=
  -((n:ℂ)+1)^5 * (w-2*n-1)*(w-2*n-2)*(w+3*n+1)*(w+3*n+2)*(w+3*n+3) /
    (D n * (w+n+1)^5)
def U : ℕ → ℂ → ℂ
  | 0, w => 1 / w^4
  | n+1, w => U n w * R n w
def F (n : ℕ) (w : ℂ) : ℂ := (2*w+n)*U n w
def G (n : ℕ) (w : ℂ) : ℂ :=
  -(w-2*n-1) * P (n+1) (w-1) / D n * U n w
def T (n : ℕ) : ℝ :=
  let t := n+1
  (-1:ℝ)^t * (566*(t:ℝ)^2-445*t+89) * ((3*t).choose t : ℝ) /
    ((t:ℝ)^4 * (2*t-1) * (3*t-1) * ((2*t).choose t : ℝ)^3)
end
end Jha

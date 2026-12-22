import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
namespace Four.GS

/-- L = 2l+1. All exponents except r can be natural numbers. -/
structure Params (d n D M m l : ℕ) (r : ℤ) : Prop where
  hd : d = 2*m+5
  low : 5 ≤ d
  odd : Odd d
  cop : Nat.Coprime d r.natAbs
  dn : Nat.Coprime d n
  hn : 1 < n
  small : M < n
  pos : 0 < D
  hL : (d:ℤ)*(↑(2*l+1 : ℕ)) = 2*n + r
  hD : 2*(D:ℤ) = d-r-2
  hM : M+(2*l+1) = n
  bal : M = D + (2*m+3)*l
  stop : r + (d:ℤ)*M = ((d-2:ℕ):ℤ)*n

end Four.GS

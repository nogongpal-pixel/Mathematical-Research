import Four.WeightFour
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Four.WeightFour

/-- Use H₁(1) as the first-weight parameter. No Fermat quotient is needed. -/
def Wvec (p : ℕ) [Fact p.Prime] (i : ℕ) : ZMod p :=
  let pair (s t n : ℕ) := H2 p s t (n / 4) (n % 4)
  let triple (s t u n : ℕ) := H3 p s t u (n / 16) ((n / 4) % 4) (n % 4)
  if i = 0 then 0 else
  if i ≤ 64  then triple 2 1 1 (64-i) else
  if i ≤ 128 then triple 1 2 1 (128-i) else
  if i ≤ 192 then triple 1 1 2 (192-i) else
  if i ≤ 208 then pair 3 1 (208-i) else
  if i ≤ 224 then pair 2 2 (224-i) else
  if i ≤ 240 then pair 1 3 (240-i) else
  if i ≤ 304 then H1 p 1 1 * triple 1 1 1 (304-i) else
  if i ≤ 320 then B p * pair 1 1 (320-i) else
  if i ≤ 336 then H1 p 1 1 ^ 2 * pair 1 1 (336-i) else
  if i ≤ 352 then H1 p 1 1 * pair 2 1 (352-i) else
  if i ≤ 368 then H1 p 1 1 * pair 1 2 (368-i) else
  if i = 369 then D p else
  if i = 370 then B p ^ 2 else
  if i = 371 then H1 p 1 1 * C p else
  if i = 372 then H1 p 1 1 ^ 2 * B p else
  if i = 373 then H1 p 1 1 ^ 4 else 0

end Four.WeightFour

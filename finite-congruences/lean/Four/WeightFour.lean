import Four.Linear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-!
# Weight four at level four

The hypotheses of the three implications below are the selected input
equations evaluated on the actual filtered sums. Their derivation is given
in the paper. The integer combinations and their interpretation in the
prime field are verified here, including cancellation of all three scales.
-/
namespace Four.WeightFour
open Finset Four.Arithmetic Four.Linear

/-- The residue of -p*j in ℤ/4ℤ. -/
def rho (p j : ℕ) : ZMod 4 := -(p : ZMod 4) * j

/-- Depth one, in the normalized residue convention. -/
def H1 (p : ℕ) [Fact p.Prime] (s a : ℕ) : ZMod p :=
  ∑ j ∈ Ico 1 p with rho p j = a, 1 / (j : ZMod p)^s

/-- Depth two. The second index is strictly larger than the first. -/
def H2 (p : ℕ) [Fact p.Prime] (s t a b : ℕ) : ZMod p :=
  ∑ j ∈ Ico 1 p with rho p j = a, ∑ k ∈ Ico (j+1) p with rho p k = b,
    1 / ((j : ZMod p)^s * (k : ZMod p)^t)

/-- Depth three, with increasing indices. -/
def H3 (p : ℕ) [Fact p.Prime] (s t u a b c : ℕ) : ZMod p :=
  ∑ j ∈ Ico 1 p with rho p j = a, ∑ k ∈ Ico (j+1) p with rho p k = b,
    ∑ l ∈ Ico (k+1) p with rho p l = c,
      1 / ((j : ZMod p)^s * (k : ZMod p)^t * (l : ZMod p)^u)

def A (p : ℕ) [Fact p.Prime] : ZMod p := (((2^(p-1)-1)/p : ℕ) : ZMod p) / 4
def B (p : ℕ) [Fact p.Prime] : ZMod p := H1 p 2 1
def C (p : ℕ) [Fact p.Prime] : ZMod p := (H1 p 3 3 - H1 p 3 1) / 2
def D (p : ℕ) [Fact p.Prime] : ZMod p := H1 p 4 1

/-- All 373 columns in the one-based order of `Four.Linear`.
Within a family ending at column e, the base-four digits of e-i are
the residue labels of column i, with the first label most significant. -/
def evalVec (p : ℕ) [Fact p.Prime] (i : ℕ) : ZMod p :=
  let pair (s t n : ℕ) := H2 p s t (n / 4) (n % 4)
  let triple (s t u n : ℕ) := H3 p s t u (n / 16) ((n / 4) % 4) (n % 4)
  if i = 0 then 0 else
  if i ≤ 64  then triple 2 1 1 (64-i) else
  if i ≤ 128 then triple 1 2 1 (128-i) else
  if i ≤ 192 then triple 1 1 2 (192-i) else
  if i ≤ 208 then pair 3 1 (208-i) else
  if i ≤ 224 then pair 2 2 (224-i) else
  if i ≤ 240 then pair 1 3 (240-i) else
  if i ≤ 304 then A p * triple 1 1 1 (304-i) else
  if i ≤ 320 then B p * pair 1 1 (320-i) else
  if i ≤ 336 then A p ^ 2 * pair 1 1 (336-i) else
  if i ≤ 352 then A p * pair 2 1 (352-i) else
  if i ≤ 368 then A p * pair 1 2 (368-i) else
  if i = 369 then D p else
  if i = 370 then B p ^ 2 else
  if i = 371 then A p * C p else
  if i = 372 then A p ^ 2 * B p else
  if i = 373 then A p ^ 4 else 0

variable {p : ℕ} [Fact p.Prime]

private lemma smallUnit {n : ℕ} (hn : 0 < n) (h : n < p) : IsUnit (n : ZMod p) :=
  isUnit_iff_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn h))

private theorem scales (hp : 5 < p) :
    IsUnit ((64 : ℤ) : ZMod p) ∧ IsUnit ((3456 : ℤ) : ZMod p) ∧
    IsUnit ((432 : ℤ) : ZMod p) := by
  have u : IsUnit (2 : ZMod p) := smallUnit (n := 2) (by decide) (by omega)
  have v : IsUnit (3 : ZMod p) := smallUnit (n := 3) (by decide) (by omega)
  simpa only [show ((64 : ℤ) : ZMod p) = 2^6 from by norm_num,
    show ((3456 : ℤ) : ZMod p) = 2^7 * 3^3 from by norm_num,
    show ((432 : ℤ) : ZMod p) = 2^4 * 3^3 from by norm_num] using
      And.intro (u.pow 6) (And.intro ((u.pow 7).mul (v.pow 3)) ((u.pow 4).mul (v.pow 3)))

/-- The double-sum consequence of the selected equations. -/
theorem double_sum (hp : 5 < p) (h : equations (evalVec p) cert1) :
    4 * H2 p 1 3 2 0 = 2 * H2 p 1 3 0 0 - H1 p 4 1 := by
  have h₁ := relation1 _ (scales hp).1 h
  norm_num [target1, ev] at h₁
  rw [show evalVec p 232 = H2 p 1 3 2 0 from rfl,
      show evalVec p 369 = H1 p 4 1 from rfl,
      show evalVec p 240 = H2 p 1 3 0 0 from rfl] at h₁
  linear_combination h₁

/-- The first triple-sum consequence. -/
theorem triple_first (hp : 5 < p) (h : equations (evalVec p) cert2) :
    36 * H3 p 1 1 2 1 2 1 =
      -4 * H3 p 1 1 2 0 0 0 - 2 * H2 p 1 3 0 0 + 2 * H1 p 4 1 - H1 p 2 1 ^ 2 := by
  have h₂ := relation2 _ (scales hp).2.1 h
  norm_num [target2, ev] at h₂
  rw [show evalVec p 167 = H3 p 1 1 2 1 2 1 from rfl,
      show evalVec p 369 = H1 p 4 1 from rfl,
      show evalVec p 370 = H1 p 2 1 ^ 2 from rfl,
      show evalVec p 192 = H3 p 1 1 2 0 0 0 from rfl,
      show evalVec p 240 = H2 p 1 3 0 0 from rfl] at h₂
  linear_combination h₂

/-- The second triple-sum consequence. -/
theorem triple_second (hp : 5 < p) (h : equations (evalVec p) cert3) :
    72 * H3 p 1 1 2 1 2 3 =
      40 * H3 p 1 1 2 0 0 0 + 32 * H2 p 1 3 0 0 + H1 p 4 1 + 10 * H1 p 2 1 ^ 2 := by
  have h₃ := relation3 _ (scales hp).2.2 h
  norm_num [target3, ev] at h₃
  rw [show evalVec p 165 = H3 p 1 1 2 1 2 3 from rfl,
      show evalVec p 369 = H1 p 4 1 from rfl,
      show evalVec p 370 = H1 p 2 1 ^ 2 from rfl,
      show evalVec p 192 = H3 p 1 1 2 0 0 0 from rfl,
      show evalVec p 240 = H2 p 1 3 0 0 from rfl] at h₃
  linear_combination h₃

end Four.WeightFour

import Four.WeightMain
import Four.W4Depth

/-! # The residual of the weight-three relation
The level-four coordinates used by the certificate agree with the original
residue classes when the prime is three modulo four. -/

namespace Four.SZ

open Four.WeightFour Finset

/-- The residual Δ of (5.1) in the columns used for the integer calculation. -/
def delta (p : ℕ) [Fact p.Prime] : ZMod p :=
  H2 p 1 2 0 1 + H2 p 1 2 0 0 / 3 + 3 * (A p * B p) - 11 * C p

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private lemma colour_eq (hp4 : p % 4 = 3) (j a : ℕ) (ha : a < 4) :
    rho p j = (a : ZMod 4) ↔ j % 4 = a := by
  have e : -(p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, hp4]; decide
  rw [rho, e, one_mul, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt ha]

/-- Original double sum X_{0,s}. -/
def rawX (p s : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ j ∈ Ico 1 p, ∑ k ∈ Ico (j+1) p,
    if j%4=0 ∧ k%4=s then 1 / ((j:ZMod p) * (k:ZMod p)^2) else 0

/-- Original single sum Z_a(r). -/
def rawZ (p a r : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ j ∈ Ico 1 p with j%4=r, 1 / (j:ZMod p)^a

private lemma single_eq (hp4 : p % 4 = 3) (a r : ℕ) (hr : r < 4) :
    H1 p a r = rawZ p a r := by
  simp only [H1, rawZ, sum_filter, fun j => colour_eq hp4 j r hr]

private lemma double_eq (hp4 : p % 4 = 3) (s : ℕ) (hs : s < 4) :
    H2 p 1 2 0 s = rawX p s := by
  simp only [H2, rawX, pow_one, sum_filter, fun j => colour_eq hp4 j 0 (by decide),
    fun j => colour_eq hp4 j s hs]
  exact sum_congr rfl fun j _ => by by_cases hj : j%4=0 <;> simp [hj]

/-- Δ is the left side of (5.1) minus the right side in ordinary residues. -/
theorem delta_eq (hp : 7 < p) (hp4 : p % 4 = 3) :
    let q : ZMod p := ((2^(p-1)-1)/p : ℕ)
    delta p = rawX p 1 + rawX p 0 / 3 + 3 * q * rawZ p 2 1 / 4 - 11 * rawZ p 3 1 / 7 := by
  have h7 : (7 : ZMod p) ≠ 0 :=
    by simpa using Four.Weight.castNZ (K := ZMod p) (by decide : 0 < 7) hp
  rw [delta, double_eq hp4 1 (by decide), double_eq hp4 0 (by decide), A, B,
    ← single_eq hp4 2 1 (by decide), ← single_eq hp4 3 1 (by decide),
    single_3_1 (show 5 < p by omega), mul_div_assoc 11, mul_div_cancel_left₀ _ h7]
  ring

/-- The column residual vanishes exactly when Jha's displayed double-sum
relation holds with both implicit single residues set to one. -/
theorem delta_eq_zero_iff (hp : 7 < p) (hp4 : p % 4 = 3) :
    let q : ZMod p := ((2^(p-1)-1)/p : ℕ)
    delta p = 0 ↔ rawX p 1 + rawX p 0 / 3 =
      -3/4 * q * rawZ p 2 1 + 11/7 * rawZ p 3 1 := by
  rw [delta_eq hp hp4, sub_eq_zero, ← eq_sub_iff_add_eq]
  simp only [sub_eq_add_neg, div_mul_eq_mul_div, neg_mul, neg_div, add_comm]

/-- Apply the independent finite-sum proof of Theorem 5.1. -/
theorem delta_zero (hp : 7 < p) (hp4 : p % 4 = 3) : delta p = 0 :=
  (delta_eq_zero_iff hp hp4).2 (Four.Weight.weight_three_zmod hp hp4)

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The regular weight-three formula at 7 uses residue 0 in the cubic
term, so its denominator is 9 instead of 7. -/
theorem weight_three_seven :
    let q : ZMod 7 := ((2^(7-1)-1)/7 : ℕ)
    rawX 7 1 + rawX 7 0 / 3 = -3/4 * q * rawZ 7 2 1 - 11/9 * rawZ 7 3 0 := by
  norm_num [rawX, rawZ, sum_filter, sum_Ico_eq_sum_range, sum_range_succ]
  field_simp [show (25 : ZMod 7) ≠ 0 by decide, show (4 : ZMod 7) ≠ 0 by decide,
    show (9 : ZMod 7) ≠ 0 by decide, show (64 : ZMod 7) ≠ 0 by decide]
  decide +kernel

end Four.SZ

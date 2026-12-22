import Four.SZBridge
import Four.SZDelta
import Four.SZFourier
import Four.SZRows
import Mathlib.Tactic.IntervalCases

/-!
# The finite Singer–Zhao relation and the weight-three equation

First prove the comparison by evaluating the two integer certificates
on finite sums. The comparison itself does not use the vanishing of Δ.
Then use the independent weight-three theorem to deduce the identity.
-/
namespace Four.SZ
open Four.Arithmetic Four.WeightFour Finset
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

private lemma colY (r s : ℕ) (hr : r < 4) (hs : s < 4) :
    values p (17+4*r+s) = H2 p 2 1 r s := by
  interval_cases r <;> interval_cases s <;> rfl

private lemma colH (r s t : ℕ) (hr : r < 4) (hs : s < 4) (ht : t < 4) :
    values p (33+16*r+4*s+t) = H3 p 1 1 1 r s t := by
  interval_cases r <;> interval_cases s <;> interval_cases t <;> rfl

private lemma map_ev (φ : ZMod p →+* K) (v : Vec) (n : ℕ) :
    ev (fun k => φ (values p k)) v n = φ (ev (values p) v n) := by
  induction v generalizing n with
  | z => simp [ev]
  | t a l r hl hr => simp [ev, hl, hr]

private lemma eval_zero (hp : 5 < p) :
    ev (values p) targetReal 1 = 0 ∧ ev (values p) targetImag 1 = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := Depth.nz hp (n:=2) (by decide) (by decide)
  have h5 : (5 : ZMod p) ≠ 0 := Depth.nz hp (n:=5) (by decide) (by decide)
  have u10 : IsUnit ((10 : ℤ) : ZMod p) := by
    norm_num
    rw [show (10 : ZMod p) = 2 * 5 by norm_num]
    exact mul_ne_zero h2 h5
  have u5 : IsUnit ((5 : ℤ) : ZMod p) := by norm_num; exact h5
  exact ⟨sound (values p) _ _ _ checkedReal u10 (premisesReal hp),
    sound (values p) _ _ _ checkedImag u5 (premisesImag hp)⟩

private lemma scaled (hp : 5 < p) :
    3 * values p 2 + values p 1 + 9 * values p 113 - 33 * values p 114 =
      3 * delta p := by
  have h3 : (3 : ZMod p) ≠ 0 := Depth.nz hp (n:=3) (by decide) (by decide)
  rw [val1, val0, val112, val113, delta]
  field_simp
  ring

/-- Left minus right of the weight-three display on p. 16 of arXiv:1512.03691v1. -/
def residual (p : ℕ) (i : K) : K :=
  (15 - 66*i) * U K p -
    48 * ((1+i)*T p i 1 1 0 - (1+2*i)*T p i 1 1 1 +
      2*(1-i)*T p i 1 0 1 - 3*(1-i)*T p i 1 0 0)

variable [Algebra (ZMod p) K]

private lemma sections (hp4 : p % 4 = 3) {i : K} (hi : i^2 = -1) :
    (∑ r ∈ range 4, sectionSum (fun k => algebraMap (ZMod p) K (values p k)) i r) =
      residual p i := by
  let f := fun k => algebraMap (ZMod p) K (values p k)
  have hU : (∑ r ∈ range 4, partU f r) = U K p := by
    rw [U_expand (p:=p) (K:=K)]
    refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => ?_
    simp only [f, colY r s (mem_range.mp hr) (mem_range.mp hs)]
  have hT (u v w : ℕ) : (∑ r ∈ range 4, partT f i r u v w) = T p i u v w := by
    rw [T_expand hp4 hi]
    refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    simp only [f, colH r s t (mem_range.mp hr) (mem_range.mp hs) (mem_range.mp ht)]
  rw [section_add, hU, hT, hT, hT, hT]
  rfl

/-- Proposition 5.3. The factor relating the two residuals is explicit. -/
theorem comparison (hp : 7 < p) (hp4 : p % 4 = 3) {i : K} (hi : i^2 = -1) :
    residual p i = 576 * (1-i) * algebraMap (ZMod p) K (delta p) := by
  have hp5 : 5 < p := by omega
  obtain ⟨hr, hm⟩ := eval_zero hp5
  have e := components (fun k => algebraMap (ZMod p) K (values p k)) i hi
  rw [map_ev, map_ev, hr, hm, map_zero, mul_zero, add_zero, sections hp4 hi] at e
  have d := congrArg (algebraMap (ZMod p) K) (scaled hp5)
  simp only [map_sub, map_add, map_mul, map_ofNat] at d
  rw [d] at e
  linear_combination -e

/-- Exact equivalence to the equation in the original residue classes. -/
theorem comparison_iff (hp : 7 < p) (hp4 : p % 4 = 3) {i : K} (hi : i^2 = -1) :
    let q : ZMod p := ((2^(p-1)-1)/p : ℕ)
    residual p i = 0 ↔ rawX p 1 + rawX p 0 / 3 =
      -3/4 * q * rawZ p 2 1 + 11/7 * rawZ p 3 1 := by
  have hp5 : 5 < p := by omega
  have h2 : (2 : ZMod p) ≠ 0 := Depth.nz hp5 (n:=2) (by decide) (by decide)
  have h3 : (3 : ZMod p) ≠ 0 := Depth.nz hp5 (n:=3) (by decide) (by decide)
  have h576 : (576 : ZMod p) ≠ 0 := by
    rw [show (576 : ZMod p) = 2^6 * 3^2 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have two : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective).mpr h2
  have scalar : (576 : K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective).mpr h576
  have diff : 1 - i ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at hi
    exact two (by linear_combination hi)
  refine Iff.trans ?_ (delta_eq_zero_iff hp hp4)
  rw [comparison hp hp4 hi, mul_eq_zero, or_iff_right
    (mul_ne_zero scalar diff), map_eq_zero_iff _ (algebraMap (ZMod p) K).injective]

/-- The finite colored identity itself, at any square root of −1. -/
theorem singer_zhao (hp : 7 < p) (hp4 : p % 4 = 3) {i : K} (hi : i^2 = -1) :
    (15 - 66*i) * U K p =
      48 * ((1+i)*T p i 1 1 0 - (1+2*i)*T p i 1 1 1 +
        2*(1-i)*T p i 1 0 1 - 3*(1-i)*T p i 1 0 0) := by
  apply sub_eq_zero.mp
  change residual p i = 0
  rw [comparison hp hp4 hi, delta_zero hp hp4, map_zero, mul_zero]

end Four.SZ

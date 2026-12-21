import Four.TowerExtra
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Data.Rat.Lemmas

namespace Four.Tower
open Finset

private lemma integral_mul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x*y).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd _ _))).elim hx hy

private lemma integral_sub {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬p ∣ x.den) (hy : ¬p ∣ y.den) : ¬p ∣ (x-y).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd _ _))).elim hx hy

private lemma integral_sum {p n : ℕ} (hp : p.Prime) {f : ℕ → ℚ}
    (hf : ∀ i < n, ¬p ∣ (f i).den) : ¬p ∣ (∑ i ∈ range n, f i).den := by
  induction n with
  | zero => simpa using hp.not_dvd_one
  | succ n ih =>
    rw [sum_range_succ]
    exact fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))).elim
      (ih fun i hi => hf i (by omega)) (hf n (by omega))

private lemma reciprocal_den (n : ℕ) (hn : 0 < n) : ((n : ℚ)⁻¹).den = n := by
  rw [Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]; simp

/-- All Bernoulli denominators through index p−2 are prime to p. -/
theorem bernoulli_den_unit {p n : ℕ} (hp : p.Prime) (hn : n+1 < p) :
    ¬p ∣ (bernoulli n).den := by
  have aux : ∀ j, j + 1 < p → ¬ p ∣ (bernoulli' j).den := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      rw [bernoulli'_def]
      apply integral_sub hp (by simpa using hp.not_dvd_one)
      apply integral_sum hp
      intro i hi
      apply integral_mul hp _ (ih i hi (by omega))
      rw [div_eq_mul_inv]
      apply integral_mul hp (by simpa using hp.not_dvd_one)
      have he : (j : ℚ) - i + 1 = ((j-i+1 : ℕ) : ℚ) := by
        rw [Nat.cast_add, Nat.cast_sub hi.le, Nat.cast_one]
      rw [he, reciprocal_den _ (by omega)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  by_cases h : n=1
  · subst n
    rw [bernoulli_one]
    rw [show (-1 / 2 : ℚ).den = 2 by decide +kernel]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hn
  · rw [bernoulli_eq_bernoulli'_of_ne_one h]
    exact aux _ hn

/-- The normalized numerator/denominator residue of a rational number.
Only its use with a denominator prime to p represents reduction. -/
def rationalResidue (p : ℕ) (q : ℚ) : R p := (q.num : R p) * (q.den : R p)⁻¹

theorem reduced_rationalResidue {p : ℕ} (hp : p.Prime) (q : ℚ) (hq : ¬p ∣ q.den) :
    Reduced p q (rationalResidue p q) := by
  have hu : IsUnit (q.den : R p) := (ZMod.isUnit_iff_coprime q.den _).mpr
    (((hp.coprime_iff_not_dvd.mpr hq).symm).pow_right 4)
  exact ⟨q.num, q.den, hq, Rat.mul_den_eq_num _,
    by rw [rationalResidue, mul_assoc, mul_comm _ (q.den : R p), ZMod.mul_inv_of_unit _ hu, mul_one]⟩

theorem bernoulli_residue {p : ℕ} (hp : p.Prime) (h5 : 5 < p) :
    Reduced p (bernoulli (p-3)) (rationalResidue p (bernoulli (p-3))) :=
  reduced_rationalResidue hp _ (bernoulli_den_unit hp (by omega))

end Four.Tower

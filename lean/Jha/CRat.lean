import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reduction of Jha's rational sum at p. The possible factor 3t - 1 = p
is cancelled in ℚ before passing to the residue field. -/
namespace Jha.C

private def top (t : ℕ) : ℤ :=
  (-1:ℤ)^t * (566*(t:ℤ)^2-445*t+89) * 3 * t * ((3*t-2).factorial : ℤ) * (t.factorial : ℤ)^5

private def bottom (t : ℕ) : ℤ :=
  (t:ℤ)^4 * (2*t-1) * ((2*t).factorial : ℤ)^4

private lemma fac_ne (t : ℕ) : (t.factorial : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)

private lemma choose_eq_fac {a b c : ℕ} (h : c = a + b) :
    (c.choose b : ℚ) = (c.factorial : ℚ) / ((a.factorial : ℚ) * b.factorial) := by
  apply (eq_div_iff (mul_ne_zero (fac_ne a) (fac_ne b))).mpr
  rw [h, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, Nat.add_choose_mul_factorial_mul_factorial]

private lemma cancel_term (t : ℕ) (ht : 0 < t) :
    (-1:ℚ)^t * (566*(t:ℚ)^2-445*t+89) * ((3*t).choose t : ℚ) /
      ((t:ℚ)^4 * (2*t-1) * (3*t-1) * ((2*t).choose t : ℚ)^3) =
      Rat.divInt (top t) (bottom t) := by
  have ht' : (t:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have h2 : 2*(t:ℚ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show 2*t ≠ 1 from by omega)
  have h3 : 3*(t:ℚ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show 3*t ≠ 1 from by omega)
  have hfac : ((3*t).factorial : ℚ) =
      (3*t : ℚ) * ((3*t-1) * ((3*t-2).factorial : ℚ)) := by
    have hh : (3*t).factorial = 3*t * ((3*t-1) * (3*t-2).factorial) := by
      conv_lhs =>
        rw [show 3*t = 3*t-2+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      rw [show 3*t-2+1+1 = 3*t from by omega, show 3*t-2+1 = 3*t-1 from by omega]
    rw [hh, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ 3*t by omega)]
    push_cast
    rfl
  rw [choose_eq_fac (show 3*t=2*t+t by omega), choose_eq_fac (show 2*t=t+t by omega),
      hfac, Rat.divInt_eq_div]
  unfold top bottom
  push_cast
  have h3' : (t:ℚ)*3 - 1 ≠ 0 := by rwa [mul_comm]
  have h2' : (t:ℚ)*2 - 1 ≠ 0 := by rwa [mul_comm]
  field_simp [fac_ne, ht', h2, h3, h2', h3']

variable {p : ℕ} [Fact p.Prime]

private lemma cast_lt {k : ℕ} (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff k p).not.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)

private lemma fac_lt (k : ℕ) (hlt : k < p) : (k.factorial : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (cast_lt (by omega) hlt) (ih (by omega))

private lemma bottom_ne (t : ℕ) (ht : 0 < t) (hlt : 2*t < p) :
    (bottom t : ZMod p) ≠ 0 := by
  have h2 : 2*(t : ZMod p)-1 ≠ 0 := by
    have h := cast_lt (show 0 < 2*t-1 by omega) (show 2*t-1 < p by omega)
    rw [Nat.cast_sub (show 1 ≤ 2*t by omega)] at h
    push_cast at h
    exact h
  unfold bottom
  push_cast
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (cast_lt ht (by omega))) h2)
    (pow_ne_zero 4 (fac_lt _ hlt))

private lemma reduce_sum (m : ℕ) (f : ℕ → ℚ) (hf : ∀ i < m, ¬p ∣ (f i).den) :
    (¬p ∣ (∑ i ∈ Finset.range m, f i).den) ∧
    ((∑ i ∈ Finset.range m, f i : ℚ) : ZMod p) = ∑ i ∈ Finset.range m, (f i : ZMod p) := by
  induction m with
  | zero => simp [Nat.Prime.not_dvd_one (Fact.out : p.Prime)]
  | succ m ih =>
    obtain ⟨hn, he⟩ := ih (fun i hi => hf i (by omega))
    have ht := hf m (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨fun h => ?_, ?_⟩
    · have hd := dvd_trans h (Rat.add_den_dvd _ _)
      exact ((Fact.out : p.Prime).dvd_mul.mp hd).elim hn ht
    · rw [Rat.cast_add_of_ne_zero ((ZMod.natCast_eq_zero_iff _ p).not.mpr hn)
        ((ZMod.natCast_eq_zero_iff _ p).not.mpr ht), he]

/-- The factorial congruence implies both p-integrality and the divisibility of
the reduced numerator of the sum in Jha's original binomial notation. -/
theorem rational_congruence {m : ℕ} (_hp : 5 < p) (hm : 2*m+1=p)
    (h : (∑ i ∈ Finset.range m, let t := i+1
        (-1:ZMod p)^t * (566*(t:ZMod p)^2-445*t+89) * 3 * t * ((3*t-2).factorial : ZMod p) *
          (t.factorial : ZMod p)^5 / ((t:ZMod p)^4 * (2*t-1) * ((2*t).factorial : ZMod p)^4)) = 0) :
    let s : ℚ := ∑ i ∈ Finset.range m, let t := i+1
      (-1:ℚ)^t * (566*(t:ℚ)^2-445*t+89) * ((3*t).choose t : ℚ) /
        ((t:ℚ)^4 * (2*t-1) * (3*t-1) * ((2*t).choose t : ℚ)^3)
    (p:ℤ) ∣ s.num ∧ ¬p ∣ s.den := by
  dsimp only
  simp_rw [cancel_term _ (Nat.succ_pos _)]
  let f := fun i : ℕ => Rat.divInt (top (i+1)) (bottom (i+1))
  have hb : ∀ i < m, (bottom (i+1) : ZMod p) ≠ 0 :=
    fun i hi => bottom_ne _ (by omega) (by omega)
  have hf : ∀ i < m, ¬p ∣ (f i).den := by
    intro i hi hd
    exact hb i hi ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr hd) (Rat.den_dvd _ _)))
  obtain ⟨hd, he⟩ := reduce_sum m f hf
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_, hd⟩
  have hsum : ((∑ i ∈ Finset.range m, f i : ℚ) : ZMod p) = 0 := by
    rw [he, ← h]
    apply Finset.sum_congr rfl
    intro i hi
    unfold f
    rw [Rat.cast_divInt_of_ne_zero _ (hb _ (Finset.mem_range.mp hi))]
    unfold top bottom
    push_cast
    rfl
  rw [Rat.cast_def, div_eq_zero_iff] at hsum
  exact hsum.resolve_right ((ZMod.natCast_eq_zero_iff _ p).not.mpr hd)

end Jha.C

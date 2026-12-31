module

public import MirrorPeriods.Index.Fractions

/-!
# Coefficientwise majorants for the backward polynomials
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial Finset

def Envelope (p : ℤ[X]) (h : ℤ) : Prop :=
  ∃ q : ℤ[X], (∀ i, |p.coeff i| ≤ q.coeff i) ∧ q.eval 1 ≤ h

variable {p q : ℤ[X]} {a b n m : ℕ} {h k : ℤ}

theorem Envelope.coeff (hp : Envelope p h) (i : ℕ) : |p.coeff i| ≤ h := by
  obtain ⟨q, hl, hu⟩ := hp
  apply (hl i).trans
  apply le_trans _ hu
  rw [eval_eq_sum]
  simp only [Polynomial.sum, one_pow, mul_one]
  have hq (j : ℕ) : 0 ≤ q.coeff j := (abs_nonneg _).trans (hl j)
  by_cases hm : i ∈ q.support
  · exact single_le_sum (fun j _ => hq j) hm
  rw [notMem_support_iff.mp hm]
  exact sum_nonneg (fun j _ => hq j)

theorem Envelope.mono (hp : Envelope p h) (e : h ≤ k) : Envelope p k := by
  obtain ⟨r, hl, hu⟩ := hp
  exact ⟨r, hl, hu.trans e⟩

theorem Envelope.add (hp : Envelope p h) (hq : Envelope q k) : Envelope (p + q) (h + k) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨s, hs, es⟩ := hq
  refine ⟨r + s, ?_, ?_⟩
  · intro i
    rw [coeff_add, coeff_add]
    exact (abs_add_le _ _).trans (add_le_add (hr i) (hs i))
  rw [eval_add]
  exact add_le_add er es

theorem Envelope.neg (hp : Envelope p h) : Envelope (-p) h := by
  obtain ⟨r, hr, er⟩ := hp
  refine ⟨r, ?_, er⟩
  intro i
  simpa using hr i

theorem Envelope.sub (hp : Envelope p h) (hq : Envelope q k) : Envelope (p - q) (h + k) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem Envelope.mul (hp : Envelope p h) (hq : Envelope q k) : Envelope (p * q) (h * k) := by
  obtain ⟨r, hr, er⟩ := hp
  obtain ⟨s, hs, es⟩ := hq
  refine ⟨r * s, ?_, ?_⟩
  · intro i
    rw [coeff_mul, coeff_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum ?_
    intro z _
    rw [abs_mul]
    exact mul_le_mul (hr _) (hs _) (abs_nonneg _) ((abs_nonneg _).trans (hr _))
  rw [eval_mul]
  have hs0 : 0 ≤ s.eval 1 := by
    simp only [eval_eq_sum, Polynomial.sum, one_pow, mul_one]
    exact sum_nonneg (fun j _ => (abs_nonneg _).trans (hs j))
  have hr0 : 0 ≤ r.eval 1 := by
    simp only [eval_eq_sum, Polynomial.sum, one_pow, mul_one]
    exact sum_nonneg (fun j _ => (abs_nonneg _).trans (hr j))
  exact mul_le_mul er es hs0 (hr0.trans er)

theorem envelope_C (x : ℤ) : Envelope (C x) |x| := by
  refine ⟨C |x|, ?_, ?_⟩
  · intro i
    simp only [coeff_C]
    split <;> simp
  simp

theorem envelope_X : Envelope X 1 := by
  refine ⟨X, ?_, ?_⟩
  · intro i
    simp only [coeff_X]
    split <;> simp
  simp

theorem envelope_one : Envelope 1 1 := by
  simpa using envelope_C 1

theorem Envelope.pow (hp : Envelope p h) (n : ℕ) : Envelope (p ^ n) (h ^ n) := by
  induction n with
  | zero => simpa using envelope_one
  | succ n ih =>
    simpa only [pow_succ] using ih.mul hp

/-- Bit budget for an integral polynomial, also controlling all coefficients. -/
def Tiny (p : ℤ[X]) (n : ℕ) := Envelope p (2^n)

theorem Tiny.coeff (hp : Tiny p n) (i : ℕ) : |p.coeff i| ≤ (2:ℤ)^n :=
  Envelope.coeff hp i

theorem Tiny.mono (hp : Tiny p n) (e : n ≤ m) : Tiny p m := by
  exact Envelope.mono hp (pow_le_pow_right₀ (by decide) e)

theorem Tiny.neg (hp : Tiny p n) : Tiny (-p) n := Envelope.neg hp

theorem Tiny.add (hp : Tiny p n) (hq : Tiny q m) : Tiny (p + q) (max n m + 1) := by
  apply Envelope.mono (Envelope.add (hp.mono (le_max_left n m)) (hq.mono (le_max_right n m)))
  rw [pow_succ, mul_two]

theorem Tiny.sub (hp : Tiny p n) (hq : Tiny q m) : Tiny (p - q) (max n m + 1) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

theorem Tiny.mul (hp : Tiny p n) (hq : Tiny q m) : Tiny (p * q) (n + m) := by
  simpa only [Tiny, pow_add] using Envelope.mul hp hq

theorem Tiny.pow (hp : Tiny p n) (a : ℕ) : Tiny (p ^ a) (n*a) := by
  simpa only [Tiny, pow_mul] using Envelope.pow hp a

theorem tiny_C {x : ℤ} (hx : |x| ≤ 2^n) : Tiny (C x) n :=
  (envelope_C x).mono hx

theorem tiny_X : Tiny X 0 := by
  simpa [Tiny] using envelope_X

theorem tiny_one : Tiny 1 0 := by
  simpa [Tiny] using envelope_one

end MirrorPeriods.Index

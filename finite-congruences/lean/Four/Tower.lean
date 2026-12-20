import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A prime-power induction for the normalized rows of VII, IX and VIII.

The inputs below describe the local product expansions.  The proof uses Kummer's
carry formula to discard the sparse terms, and recombines the retained blocks
in the ring of residues modulo p^4.
-/
namespace Four.Tower
open Finset
noncomputable section

abbrev R (p : ℕ) := ZMod (p^4)
def half (p r : ℕ) := p^r / 2
def carries (p s : ℕ) := ((s+s).choose s).factorization p

variable {p r s : ℕ}

theorem carry_bounds (hp : p.Prime) (hs : 0 < s) (hlt : s+s < p^r) :
    s.factorization p + carries p s < r := by
  have hl : Nat.log p (s+s) < r := Nat.log_lt_of_lt_pow (by omega) hlt
  have hu : s.factorization p < r := by
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization hs.ne').mpr h
    have := Nat.le_of_dvd hs hd
    omega
  unfold carries
  rw [Nat.factorization_choose' hp hl]
  have hsub : {i ∈ Ico 1 r | p^i ≤ s % p^i + s % p^i} ⊆ Ico (s.factorization p + 1) r := by
    intro i hi
    obtain ⟨hi, hv⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_, (mem_Ico.mp hi).2⟩
    by_contra! h
    have hd := (hp.pow_dvd_iff_le_factorization hs.ne').mpr (Nat.lt_succ_iff.mp h)
    rw [Nat.mod_eq_zero_of_dvd hd, zero_add] at hv
    exact (Nat.pow_pos hp.pos).not_ge hv
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  omega

theorem first_carry (hp : p.Prime) (hr : 2 ≤ r) (hs : 0 < s)
    (hlt : s+s < p^r) (ht : p / 2 < s % p) : 1 ≤ carries p s := by
  have hl : Nat.log p (s+s) < r := Nat.log_lt_of_lt_pow (by omega) hlt
  unfold carries
  rw [Nat.factorization_choose' hp hl]
  apply card_pos.mpr
  refine ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, hr⟩, ?_⟩⟩
  rw [pow_one]
  omega

theorem split_half (hp : p.Prime) (h5 : 5 < p) (r : ℕ) :
    half p (r+1) = p * half p r + p / 2 := by
  have ho := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow (n := r))
  have e : p^r = 2 * (p^r / 2) + 1 := by omega
  unfold half
  rw [Nat.pow_succ', show p * p^r = 2 * (p * (p^r / 2)) + p by
    calc
      p * p^r = p * (2 * (p^r/2) + 1) := congrArg (p * ·) e
      _ = _ := by ring]
  omega

private lemma sum_blocks {B : Type*} [AddCommMonoid B] (f : ℕ → B)
    (l m : ℕ) (hm : m < p)
    (hz : ∀ j < l, ∀ i < p, m < i → f (p*j+i) = 0) :
    ∑ s ∈ range (p*l+m+1), f s =
      ∑ j ∈ range (l+1), ∑ i ∈ range (m+1), f (p*j+i) := by
  have aux : ∀ a ≤ l, ∑ s ∈ range (p*a), f s =
      ∑ j ∈ range a, ∑ i ∈ range (m+1), f (p*j+i) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro ha
      rw [Nat.mul_succ, sum_range_add, ih (by omega), sum_range_succ]
      congr 1
      exact (sum_subset (range_mono (Nat.succ_le_of_lt hm))
        (fun i hi hni => hz a ha i (mem_range.mp hi) (by
          rw [mem_range] at hni
          omega))).symm
  rw [Nat.add_assoc, sum_range_add, aux l le_rfl]
  symm
  rw [sum_range_succ]

private theorem nilfour (p : ℕ) : (p : R p)^4 = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

private theorem kill {a : R p} {i : ℕ} (hi : 4 ≤ i) (ha : (p : R p)^i ∣ a) : a = 0 := by
  have h := (pow_dvd_pow (p : R p) hi).trans ha
  simpa only [nilfour, zero_dvd_iff] using h

def c (p : ℕ) : R p := (4 : R p)^(p-1)

-- A truncated exponential in a ring with P^4 = 0. The free cubic remainder
-- is multiplied by k, and vanishes when the exponent is a multiple of P.
private def model {B : Type*} [CommRing B] (P b h g e k : B) : B :=
  1 + P*k*b + P^2*k^2*h + P^3*((k^3-k)*g+k*e)

set_option maxHeartbeats 700000 in
private lemma model_step {B : Type*} [CommRing B] (P b h g e k : B)
    (hz : P^4 = 0) (hh : b^2 = 2*h) (hg : b*h = 3*g) :
    model P b h g e (k+1) = model P b h g e k * (1+P*b+P^2*h+P^3*e) := by
  unfold model
  linear_combination
    -P^2*k*hh - P^3*(k+k^2)*hg -
    (k*b*e+k^2*h^2+((k^3-k)*g+k*e)*b+
      P*(k^2*h*e+((k^3-k)*g+k*e)*h)+P^2*((k^3-k)*g+k*e)*e)*hz

/-- The two harmonic-sum inputs, and a quadratic approximation to the
normalized logarithm b. The coefficients h and g stand for b²/2 and b³/6. -/
structure Aux (p : ℕ) (b : R p) (σ τ : ℕ → R p) : Prop where
  exponential : ∃ h g e : R p, b^2 = 2*h ∧ b*h = 3*g ∧
    c p = 1 + (p : R p)*b + (p : R p)^2*h + (p : R p)^3*e
  harmonic₀ : (p : R p)^2 ∣ (∑ i ∈ range (p/2), σ i) - 2*b
  harmonic₁ : (p : R p) ∣ (∑ i ∈ range (p/2), τ i) - 2*b^2

variable {b : R p} {σ τ : ℕ → R p}

private lemma power_expand (a : Aux p b σ τ) :
    ∃ h g e : R p, b^2 = 2*h ∧
      ∀ j : ℕ, c p ^ j = model (p : R p) b h g e j := by
  obtain ⟨h,g,e,hh,hg,hc⟩ := a.exponential
  refine ⟨h,g,e,hh,?_⟩
  intro j
  induction j with
  | zero => simp [model]
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ, model_step _ _ _ _ _ _ (nilfour p) hh hg, hc]

theorem large_power (a : Aux p b σ τ) (l : ℕ) :
    c p ^ (p*l) = 1 + (p : R p)^2*l*b := by
  obtain ⟨h,g,e,_,he⟩ := power_expand a
  rw [he, Nat.cast_mul, model]
  linear_combination
    ((l : R p)^2*h + ((p : R p)^2*l^3-l)*g + l*e) * nilfour p

theorem double_power (a : Aux p b σ τ) (j : ℕ) :
    ∃ e : R p, c p ^ (2*j) = 1 + 2*(p : R p)*j*b + 2*(p : R p)^2*j^2*b^2 +
      (p : R p)^3*j*e := by
  obtain ⟨h,g,e,hh,he⟩ := power_expand a
  refine ⟨(8*(j : R p)^2-2)*g+2*e, ?_⟩
  rw [he, Nat.cast_mul, Nat.cast_two, model, hh]
  ring

/-- A centred row after division by N². The origin is included only on
the positive side. The negative-index function is zero at s=0. -/
structure Row (p : ℕ) where
  center : ℕ → R p
  pos : ℕ → ℕ → R p
  neg : ℕ → ℕ → R p

def Row.value (w : Row p) (r : ℕ) : R p :=
  w.center r * ∑ s ∈ range (half p r + 1), (w.pos r s + w.neg r s)

/-- The local hypotheses for the three rows. The exponents in the divisibility
conditions come from their product formulas. For a step from r+1 to r+2,
l = αp^r and 2z = l in the ring, so x = pj and y = x + p²z. -/
structure ScaledData (α : ℕ) (w : Row p) : Prop where
  origin : ∀ r, w.pos (r+1) 0 = 1 ∧ w.neg (r+1) 0 = 0
  pos_order : ∀ r s, 0 < s → s ≤ half p (r+1) →
    (p : R p)^(r+1-s.factorization p + 2*carries p s) ∣ w.pos (r+1) s
  neg_order : ∀ r s, 0 < s → s ≤ half p (r+1) →
    (p : R p)^(3*(r+1-s.factorization p) - 2*carries p s) ∣ w.neg (r+1) s
  scale : ∀ r, w.center (r+2) * c p ^ (p*(α*p^r)) = w.center (r+1)
  pos_align : ∀ r j, 0 < j → j ≤ half p (r+1) → ∃ e : R p,
    w.pos (r+2) (p*j) * c p ^ (2*j) = w.pos (r+1) j * (1+(p : R p)^3*e)
  neg_align : ∀ r j, 0 < j → j ≤ half p (r+1) → ∃ e : R p,
    w.neg (r+2) (p*j) = w.neg (r+1) j * (1+(p : R p)*e)

structure LocalData (α : ℕ) (w : Row p) (σ τ : ℕ → R p) : Prop extends ScaledData α w where
  expansion : ∀ r j, j ≤ half p (r+1) → ∃ (z : R p) (δ : ℕ → R p),
    ((α*p^r : ℕ) : R p) = 2*z ∧
    ∀ i < p/2, w.pos (r+2) (p*j+(i+1)) =
      w.pos (r+2) (p*j) * ((p : R p)*j+(p : R p)^2*z) *
      (σ i + (p : R p)*j*τ i + (p : R p)^2*δ i)

variable {α : ℕ} {w : Row p}

private lemma lt_power (hp : p.Prime) (h5 : 5 < p) (hs : s ≤ half p r) :
    s+s < p^r := by
  have h := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow (n := r))
  unfold half at hs
  omega

theorem pos_small (d : LocalData α w σ τ) (hp : p.Prime) (h5 : 5 < p)
    (hs : 0 < s) (ht : s ≤ half p (r+1)) : (p : R p) ∣ w.pos (r+1) s := by
  have hc := carry_bounds hp hs (lt_power hp h5 ht)
  exact (dvd_pow_self _ (by omega)).trans (d.pos_order r s hs ht)

theorem neg_small (d : LocalData α w σ τ) (hp : p.Prime) (h5 : 5 < p)
    (hs : 0 < s) (ht : s ≤ half p (r+1)) : (p : R p)^3 ∣ w.neg (r+1) s := by
  have hc := carry_bounds hp hs (lt_power hp h5 ht)
  exact (pow_dvd_pow _ (by omega)).trans (d.neg_order r s hs ht)

theorem neg_vanish (d : LocalData α w σ τ) (hp : p.Prime) (h5 : 5 < p)
    (hs : s ≤ half p (r+2)) (ht : ¬p ∣ s) : w.neg (r+2) s = 0 := by
  have h : 0 < s := Nat.pos_of_ne_zero (fun h => ht (h.symm ▸ dvd_zero p))
  have hc := carry_bounds hp h (lt_power hp h5 hs)
  have hu := Nat.factorization_eq_zero_of_not_dvd ht
  exact kill (by omega) (d.neg_order (r+1) s h hs)

theorem pos_vanish (d : LocalData α w σ τ) (hp : p.Prime) (h5 : 5 < p)
    (hs : s ≤ half p (r+2)) (ht : p / 2 < s % p) : w.pos (r+2) s = 0 := by
  have hd : ¬p ∣ s := fun h => by rw [Nat.mod_eq_zero_of_dvd h] at ht; omega
  have h : 0 < s := Nat.pos_of_ne_zero (fun h => hd (h.symm ▸ dvd_zero p))
  have hc := first_carry hp (by omega) h (lt_power hp h5 hs) ht
  have hu := Nat.factorization_eq_zero_of_not_dvd hd
  exact kill (by omega) (d.pos_order (r+1) s h hs)

private lemma align_positive (d : LocalData α w σ τ) (hp : p.Prime) (h5 : 5 < p)
    {j : ℕ} (hj : j ≤ half p (r+1)) :
    w.pos (r+2) (p*j) * c p ^ (2*j) = w.pos (r+1) j := by
  by_cases h : j = 0
  · simp [h, (d.origin r).1, (d.origin (r+1)).1]
  obtain ⟨e, he⟩ := d.pos_align r j (by omega) hj
  obtain ⟨u, hu⟩ := pos_small d hp h5 (by omega) hj
  rw [he, hu]
  linear_combination u * e * nilfour p

private lemma align_negative (a : Aux p b σ τ) (d : LocalData α w σ τ)
    (hp : p.Prime) (h5 : 5 < p) {j : ℕ} (hj : j ≤ half p (r+1)) :
    w.center (r+2) * w.neg (r+2) (p*j) = w.center (r+1) * w.neg (r+1) j := by
  by_cases h : j = 0
  · simp [h, (d.origin r).2, (d.origin (r+1)).2]
  obtain ⟨e, he⟩ := d.neg_align r j (by omega) hj
  obtain ⟨u, hu⟩ := neg_small d hp h5 (by omega) hj
  rw [← d.scale r, large_power a, he, hu]
  linear_combination w.center (r+2) * u * (e - (p : R p) * ((α*p^r : ℕ) : R p)*b) * nilfour p

-- Third-order errors gain the missing factor at j>0 from the aligned
-- coefficient A(pj). At j=0 each of these errors already has a factor j.
private lemma precision {B : Type*} [CommRing B] (P v j b z u t d e : B)
    (hz : P^4 = 0) (hv : v*P^3*j = 0) :
    v + v * (P*j+P^2*z) *
      ((2*b + P^2*u) + P*j*(2*b^2 + P*t) + P^2*d) =
    v * (1+P^2*(2*z)*b) * (1+2*P*j*b+2*P^2*j^2*b^2+P^3*j*e) := by
  linear_combination
    (u+j*t+d-2*z*b^2-e)*hv +
    v*(z*(u+j*t+d)-4*z*j^2*b^3-2*P*j*b*z*e)*hz

private lemma partial_block (d : LocalData α w σ τ) {j : ℕ} (hj : j ≤ half p (r+1)) :
    ∃ z δ : R p, ((α*p^r : ℕ) : R p) = 2*z ∧
    ∑ i ∈ range (p/2+1), w.pos (r+2) (p*j+i) =
    w.pos (r+2) (p*j) +
    w.pos (r+2) (p*j) * ((p : R p)*j+(p : R p)^2*z) *
      ((∑ i ∈ range (p/2), σ i) + (p : R p)*j*(∑ i ∈ range (p/2), τ i) + (p : R p)^2*δ) := by
  obtain ⟨z, e, hz, he⟩ := d.expansion r j hj
  refine ⟨z, ∑ i ∈ range (p/2), e i, hz, ?_⟩
  rw [sum_range_succ', add_comm, Nat.add_zero]
  congr 1
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl (fun i hi => he i (mem_range.mp hi))

theorem positive_block (a : Aux p b σ τ) (d : LocalData α w σ τ)
    (hp : p.Prime) (h5 : 5 < p) {j : ℕ} (hj : j ≤ half p (r+1)) :
    w.center (r+2) * (∑ i ∈ range (p/2+1), w.pos (r+2) (p*j+i)) =
    w.center (r+1) * w.pos (r+1) j := by
  obtain ⟨z, δ, hz, hsum⟩ := partial_block d hj
  obtain ⟨u, hu⟩ := a.harmonic₀
  obtain ⟨t, ht⟩ := a.harmonic₁
  obtain ⟨e, he⟩ := double_power a j
  have hv : w.pos (r+2) (p*j) * (p : R p)^3 * j = 0 := by
    by_cases h : j = 0
    · simp [h]
    have hj' : p*j ≤ half p (r+2) := by
      rw [split_half hp h5 (r+1)]
      exact le_trans (Nat.mul_le_mul_left p hj) (Nat.le_add_right _ _)
    obtain ⟨v, hv⟩ := pos_small d hp h5 (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero h)) hj'
    rw [hv]
    linear_combination v * (j : R p) * nilfour p
  rw [hsum, sub_eq_iff_eq_add'.mp hu, sub_eq_iff_eq_add'.mp ht,
      precision _ _ _ _ _ _ _ _ e (nilfour p) hv, ← he, ← hz, ← large_power a]
  rw [← d.scale r, ← align_positive d hp h5 hj]
  ring

private lemma small_indices (hp : p.Prime) (h5 : 5 < p) {i j : ℕ}
    (hj : j ≤ half p (r+1)) (hi : i ≤ p/2) : p*j+i ≤ half p (r+2) := by
  rw [split_half hp h5 (r+1)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hj) hi

private lemma large_indices (hp : p.Prime) (h5 : 5 < p) {i j : ℕ}
    (hj : j < half p (r+1)) (hi : i < p) : p*j+i ≤ half p (r+2) := by
  rw [split_half hp h5 (r+1)]
  have h := Nat.mul_le_mul_left p hj
  rw [Nat.mul_succ] at h
  omega

private lemma nondiv {i j : ℕ} (hi : 0 < i) (hit : i < p) : ¬p ∣ p*j+i := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hit]
  exact hi.ne'

private lemma negative_block (a : Aux p b σ τ) (d : LocalData α w σ τ)
    (hp : p.Prime) (h5 : 5 < p) {j : ℕ} (hj : j ≤ half p (r+1)) :
    w.center (r+2) * (∑ i ∈ range (p/2+1), w.neg (r+2) (p*j+i)) =
    w.center (r+1) * w.neg (r+1) j := by
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)), Nat.add_zero]
  · exact align_negative a d hp h5 hj
  · intro i hi hi0
    rw [mem_range] at hi
    exact neg_vanish d hp h5 (small_indices hp h5 hj (by omega))
      (nondiv (by omega) (by omega))

theorem row_lift (a : Aux p b σ τ) (d : LocalData α w σ τ)
    (hp : p.Prime) (h5 : 5 < p) (r : ℕ) :
    w.value (r+2) = w.value (r+1) := by
  unfold Row.value
  rw [split_half hp h5 (r+1), sum_blocks _ _ _ (show p / 2 < p by omega)]
  · rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    replace hj := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [sum_add_distrib, mul_add, mul_add, positive_block a d hp h5 hj,
      negative_block a d hp h5 hj]
  · intro j hj i hi h
    have hl := large_indices hp h5 hj hi
    rw [pos_vanish d hp h5 hl (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]; exact h),
        neg_vanish d hp h5 hl (nondiv (by omega) hi), zero_add]

theorem row_tower (a : Aux p b σ τ) (d : LocalData α w σ τ)
    (hp : p.Prime) (h5 : 5 < p) (hr : 1 ≤ r) :
    w.value r = w.value 1 := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (row_lift a d hp h5 l).trans ih


/-! ### The three sums and the finite WZ argument -/

def bin (k : ℕ) : ℚ := (2*k).choose k

def t7 (k : ℕ) : ℚ :=
  (20*(k:ℚ)^2+8*k+1) * bin k ^ 5 / (-4096:ℚ)^k

def t8 (k : ℕ) : ℚ :=
  (820*(k:ℚ)^2+180*k+13) * bin k ^ 5 / (-(2:ℚ)^20)^k

def t9 (k : ℕ) : ℚ :=
  (120*(k:ℚ)^2+34*k+3) * bin k ^ 4 * bin (2*k) / (2:ℚ)^(16*k)

def total (t : ℕ → ℚ) (N : ℕ) : ℚ := ∑ k ∈ range N, t k

def positive (V : ℕ → ℕ → ℚ) (N : ℕ) : ℚ := ∑ k ∈ range N, V N (k+1)

def nonpos (Y : ℕ → ℕ → ℚ) (N : ℕ) : ℚ := ∑ k ∈ range N, Y N k

/-- The WZ equations on a positive half-row, including the right endpoint. -/
structure WZ (t : ℕ → ℚ) (F V : ℕ → ℕ → ℚ) : Prop where
  left : ∀ n, F n 0 = t n
  above : ∀ n k, n < k → F n k = 0
  bottom : ∀ k, V 0 (k+1) = 0
  step : ∀ n k, F n k - F n (k+1) = V (n+1) (k+1) - V n (k+1)

theorem rectangle {t : ℕ → ℚ} {F V : ℕ → ℕ → ℚ} (h : WZ t F V) (N : ℕ) :
    total t N = positive V N := by
  calc
    total t N = ∑ n ∈ range N, ∑ k ∈ range N, (F n k - F n (k+1)) := by
      refine sum_congr rfl fun n hn => ?_
      rw [sum_range_sub', h.above n N (mem_range.mp hn), sub_zero, h.left]
    _ = ∑ k ∈ range N, ∑ n ∈ range N, (V (n+1) (k+1) - V n (k+1)) := by
      simp_rw [h.step]
      exact sum_comm
    _ = positive V N := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_range_sub (fun n => V n (k+1)), h.bottom, sub_zero]

/-- H n i and Y n i denote the entries G_n(-i) and X_n(-i), respectively. -/
structure Extension (H Y : ℕ → ℕ → ℚ) : Prop where
  left : ∀ n, H n 0 = t9 n
  step : ∀ n i, i < n → H n (i+1) - H n i = Y (n+1) i - Y n i
  diagonal : ∀ n, 4*(Y (n+1) n + H n n) = t8 n

theorem acceleration {H Y : ℕ → ℕ → ℚ} (h : Extension H Y) (N : ℕ) :
    total t8 N = 4 * (total t9 N + nonpos Y N) := by
  induction N with
  | zero => simp [total, nonpos]
  | succ n ih =>
    have hd : (∑ i ∈ range n, Y (n+1) i) - (∑ i ∈ range n, Y n i) =
        H n n - t9 n := by
      rw [← sum_sub_distrib, ← h.left n, ← sum_range_sub (H n)]
      exact sum_congr rfl fun i hi => (h.step n i (mem_range.mp hi)).symm
    unfold total nonpos at *
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih, ← h.diagonal n]
    linear_combination -4 * hd

/-! ### Reduction of the normalized rational numbers modulo p⁴ -/

/-- The residue of a p-integral rational. The denominator in a witness need
not be reduced, but it must be relatively prime to p. -/
def Reduced (p : ℕ) (q : ℚ) (x : R p) : Prop :=
  ∃ (n : ℤ) (d : ℕ), ¬ p ∣ d ∧ q * d = n ∧ (n : R p) = x * d

variable {q q' : ℚ} {x x' : R p}

theorem Reduced.unique (hp : p.Prime) (a : Reduced p q x) (a' : Reduced p q x') :
    x = x' := by
  obtain ⟨n,d,hd,hn,hx⟩ := a
  obtain ⟨m,e,he,hm,hx'⟩ := a'
  have hnm : n * (e:ℤ) = m * (d:ℤ) := by
    have hq : (n:ℚ) * e = (m:ℚ) * d := by rw [← hn, ← hm]; ring
    exact_mod_cast hq
  have hr := congrArg (fun a : ℤ => (a : R p)) hnm
  simp only [Int.cast_mul, Int.cast_natCast, hx, hx'] at hr
  have hu : ∀ i : ℕ, ¬p ∣ i → IsUnit (i : R p) :=
    fun i hi => (ZMod.isUnit_iff_coprime i _).mpr
      (((hp.coprime_iff_not_dvd.mpr hi).symm).pow_right 4)
  apply (hu d hd).mul_right_cancel
  apply (hu e he).mul_right_cancel
  exact hr.trans (mul_right_comm _ _ _)

theorem Reduced.add (hp : p.Prime) (a : Reduced p q x) (a' : Reduced p q' x') :
    Reduced p (q+q') (x+x') := by
  obtain ⟨n,d,hd,hn,hx⟩ := a
  obtain ⟨m,e,he,hm,hx'⟩ := a'
  refine ⟨n*e+m*d, d*e, fun h => (hp.dvd_mul.mp h).elim hd he, ?_, ?_⟩
  · push_cast
    rw [← hn, ← hm]
    ring
  · push_cast
    rw [hx, hx']
    ring

theorem Reduced.four (a : Reduced p q x) : Reduced p (4*q) (4*x) := by
  obtain ⟨n,d,hd,hn,hx⟩ := a
  refine ⟨4*n, d, hd, ?_, ?_⟩
  · push_cast
    rw [← hn, mul_assoc]
  · push_cast
    rw [hx, mul_assoc]

private theorem reduce_sum (hp : p.Prime) (f : ℕ → ℚ) (g : ℕ → R p)
    (n : ℕ) (h : ∀ i < n, Reduced p (f i) (g i)) :
    Reduced p (∑ i ∈ range n, f i) (∑ i ∈ range n, g i) := by
  induction n with
  | zero =>
    simp only [sum_range_zero]
    exact ⟨0,1,hp.not_dvd_one,by simp,by simp⟩
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add hp (h n (by omega))

/-- The pointwise link to rational summands, with indices starting at zero.
The right side is indexed by M+i and the left side by M-i for i>0. -/
def Represents (f : ℕ → ℕ → ℚ) (w : Row p) : Prop :=
  ∀ r, 1 ≤ r → ∀ i ≤ half p r,
    Reduced p (f (p^r) (half p r + i) / (p:ℚ)^(2*r)) (w.center r * w.pos r i) ∧
    Reduced p ((if i = 0 then 0 else f (p^r) (half p r - i)) / (p:ℚ)^(2*r))
      (w.center r * w.neg r i)

private theorem recenter (f : ℕ → ℚ) (m : ℕ) :
    (∑ k ∈ range (m+(m+1)), f k) =
    (∑ i ∈ range (m+1), f (m+i)) +
    (∑ i ∈ range (m+1), if i=0 then 0 else f (m-i)) := by
  rw [sum_range_add, add_comm, sum_range_succ' (fun i => if i=0 then 0 else f (m-i))]
  simp only [Nat.succ_ne_zero, if_false, if_true, add_zero, Nat.sub_add_eq]
  rw [← sum_range_reflect f m]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  congr 1
  omega

private theorem sum_div (f : ℕ → ℚ) (s : Finset ℕ) (d : ℚ) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp_rw [div_eq_mul_inv, sum_mul]

theorem Represents.sum {f : ℕ → ℕ → ℚ} (h : Represents f w)
    (hp : p.Prime) (h5 : 5 < p) (hr : 1 ≤ r) :
    Reduced p ((∑ k ∈ range (p^r), f (p^r) k) / (p:ℚ)^(2*r)) (w.value r) := by
  have hodd := Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).pow (n := r))
  have hlen : range (p^r) = range (half p r + (half p r+1)) := by
    unfold half
    congr 1
    omega
  rw [hlen, recenter, add_div, sum_div, sum_div, Row.value,
    sum_add_distrib, mul_add, mul_sum, mul_sum]
  apply Reduced.add hp
  · exact reduce_sum hp _ _ _ fun i hi => (h r hr i (Nat.le_of_lt_succ hi)).1
  · exact reduce_sum hp _ _ _ fun i hi => (h r hr i (Nat.le_of_lt_succ hi)).2

def rightSide (V : ℕ → ℕ → ℚ) (n i : ℕ) := V n (i+1)
def leftSide (Y : ℕ → ℕ → ℚ) (n i : ℕ) := Y n (n-1-i)

def harmonic (p k : ℕ) : R p := ∑ i ∈ range k, ((i:R p)+1)⁻¹

def weight₀ (p i : ℕ) : R p :=
  ((((2*(i+1)).choose (i+1) : ℕ) : R p) * ((4:R p)^(i+1))⁻¹)^2 *
    ((i:R p)+1)⁻¹

def weight₁ (p i : ℕ) : R p :=
  weight₀ p i * (4*(harmonic p (2*(i+1)) - harmonic p (i+1)) - ((i:R p)+1)⁻¹)

def normalized (p r : ℕ) (t : ℕ → ℚ) := total t (p^r) / (p:ℚ)^(2*r)

/-- The three rational congruences, with a common correction parameter z.
For Jha's base cases z is (7/6) p³ B_{p-3} in the residue ring. -/
def Conclusion (p r : ℕ) (z : R p) :=
  Reduced p (normalized p r t7) (1-z) ∧
  Reduced p (normalized p r t8) (13-z) ∧
  Reduced p (normalized p r t9) (3+3*z)

/-- Conditional transfer of the three base cases. The assumptions are
the WZ equations, pointwise residue identifications, harmonic identities
and local product estimates. No identity between whole sums or between
successive truncations is an input, except the initial values at r=1. -/
theorem three_towers (hp : p.Prime) (h5 : 5 < p) (hr : 1 ≤ r)
    {F V G X H Y : ℕ → ℕ → ℚ} {v x y : Row p} {z : R p}
    (wf : WZ t7 F V) (wg : WZ t9 G X) (eh : Extension H Y)
    (rv : Represents (rightSide V) v) (rx : Represents (rightSide X) x)
    (ry : Represents (leftSide Y) y)
    (a : Aux p b (weight₀ p) (weight₁ p))
    (dv : LocalData 3 v (weight₀ p) (weight₁ p))
    (dx : LocalData 5 x (weight₀ p) (weight₁ p))
    (dy : LocalData 3 y (weight₀ p) (weight₁ p))
    (initial : Conclusion p 1 z) : Conclusion p r z := by
  have residues : ∀ l, 1 ≤ l →
      Reduced p (normalized p l t7) (v.value l) ∧
      Reduced p (normalized p l t8) (4*(x.value l+y.value l)) ∧
      Reduced p (normalized p l t9) (x.value l) := by
    intro l hl
    have hv := rv.sum hp h5 hl
    have hx := rx.sum hp h5 hl
    have hy := ry.sum hp h5 hl
    unfold leftSide at hy
    rw [sum_range_reflect] at hy
    unfold normalized
    rw [acceleration eh, rectangle wf, rectangle wg, mul_div_assoc, add_div]
    exact ⟨hv, (hx.add hp hy).four, hx⟩
  obtain ⟨v₁,y₁,x₁⟩ := residues 1 le_rfl
  obtain ⟨vr,yr,xr⟩ := residues r hr
  obtain ⟨b₇,b₈,b₉⟩ := initial
  rw [row_tower a dv hp h5 hr, v₁.unique hp b₇] at vr
  rw [row_tower a dx hp h5 hr, row_tower a dy hp h5 hr, y₁.unique hp b₈] at yr
  rw [row_tower a dx hp h5 hr, x₁.unique hp b₉] at xr
  exact ⟨vr,yr,xr⟩

/-! ### Checking the WZ equations from neighboring factorial quotients

Here K n k is used for nonnegative arguments and D n i denotes K n (-i).
All factorial input is expressed as pointwise, denominator-cleared equalities.
In particular the WZ differences themselves are proved below.
-/

def P (n t : ℚ) := 20*n^2-12*n*t+8*n-2*t+1
def Q (n t : ℚ) := 120*n^2-84*n*t+34*n-10*t+3
abbrev h : ℚ := 1/2

def ratio₇ (n t A B C : ℚ) : Prop :=
  (n+t-h-1)*A*(n-t+1)^2 = -(n-t+h)*(t-h)^2*B ∧
  C*(n-t+1)^2 = -4*(n+h)^3*(n+t-h)*(n-t+h)*B

def ratio₉ (n t A B C : ℚ) : Prop :=
  (2*n+t-h-1)*A*(n-t+1)^2 = (t-h)^3*B ∧
  C*(n-t+1)^2 = 4*(n+h)^3*(2*n+t-h)*(2*n+t-h+1)*B

set_option maxHeartbeats 1200000 in
theorem polynomial₇ {n t A B C : ℚ} (ht : t ≤ n) (hr : ratio₇ n t A B C) :
    P n (t-1)*(n+(t-1)-h)*A - P n t*(n+t-h)*B = C - 16*n^3*B := by
  have hd : 0 < n-t+1 := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) zero_lt_one
  apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
  have ha := hr.1
  have hb := hr.2
  unfold P
  unfold h at *
  linear_combination (20*n^2-12*n*(t-1)+8*n-2*(t-1)+1) * ha - hb

set_option maxHeartbeats 1200000 in
theorem polynomial₉ {n t A B C : ℚ} (ht : t ≤ n) (hr : ratio₉ n t A B C) :
    Q n (t-1)*(2*n+(t-1)-h)*A - Q n t*(2*n+t-h)*B = C - 256*n^3*B := by
  have hd : 0 < n-t+1 := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht) zero_lt_one
  apply mul_right_cancel₀ (pow_ne_zero 2 hd.ne')
  have ha := hr.1
  have hb := hr.2
  unfold Q
  unfold h at *
  linear_combination (120*n^2-84*n*(t-1)+34*n-10*(t-1)+3) * ha - hb

abbrev Grid := ℕ → ℕ → ℚ
def F (L : Grid) (n k : ℕ) := P n k * ((n:ℚ)+k-h) * L n k
def G (K : Grid) (n k : ℕ) := Q n k * (2*(n:ℚ)+k-h) * K n k
def H (D : Grid) (n i : ℕ) := Q n (-(i:ℚ)) * (2*(n:ℚ)+(-(i:ℚ))-h) * D n i
def V (L : Grid) (n k : ℕ) := 16*(n:ℚ)^3*L n k
def X (K : Grid) (n k : ℕ) := 256*(n:ℚ)^3*K n k

structure Kernels (L K D : Grid) : Prop where
  above₇ : ∀ n k : ℕ, n < k → L n k = 0
  above₉ : ∀ n k : ℕ, n < k → K n k = 0
  initial₇ : ∀ n : ℕ, ((n:ℚ)-h)*L n 0 = bin n^5 / (-4096:ℚ)^n
  initial₉ : ∀ n : ℕ, (2*(n:ℚ)-h)*K n 0 = bin n^4 * bin (2*n) / (2:ℚ)^(16*n)
  zero_eq : ∀ n : ℕ, D n 0 = K n 0
  quotient₇ : ∀ n k : ℕ, k < n →
    ratio₇ n ((k:ℚ)+1) (L n k) (L n (k+1)) (V L (n+1) (k+1))
  quotient₉ : ∀ n k : ℕ, k < n →
    ratio₉ n ((k:ℚ)+1) (K n k) (K n (k+1)) (X K (n+1) (k+1))
  quotient₈ : ∀ n i : ℕ, i < n →
    ratio₉ n (-(i:ℚ)) (D n (i+1)) (D n i) (X D (n+1) i)
  diagonal₇ : ∀ n : ℕ, V L (n+1) (n+1) =
    4*((n:ℚ)+h)*(2*n+h)*(2*n-h)*L n n
  diagonal₉ : ∀ n : ℕ, X K (n+1) (n+1) =
    4*(3*(n:ℚ)+h)*(3*n+h+1)*(3*n-h)*K n n
  diagonal₈ : ∀ n : ℕ, ((n:ℚ)-h)*D n n = bin n^5 / (-(2:ℚ)^20)^n
  next₈ : ∀ n : ℕ, X D (n+1) n =
    ((n:ℚ)+h)^2 * (bin n^5 / (-(2:ℚ)^20)^n)

variable {L K D : Grid}

theorem Kernels.wz₇ (d : Kernels L K D) : WZ t7 (F L) (V L) := by
  constructor
  · intro n
    simp only [F, Nat.cast_zero, add_zero, mul_assoc, d.initial₇, P, t7]
    ring
  · intro n k hk
    rw [F, d.above₇ _ _ hk, mul_zero]
  · intro k
    simp [V]
  · intro n k
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · have ht : (k:ℚ)+1 ≤ n := by exact_mod_cast hkn
      have he := polynomial₇ ht (d.quotient₇ n k hkn)
      simpa only [F, Nat.cast_succ, add_sub_cancel_right, V] using he
    · rw [d.diagonal₇]
      simp only [F, V, d.above₇ _ _ (Nat.lt_succ_self _), mul_zero, sub_zero, P, h]
      ring
    · simp [F, V, d.above₇ _ _ hnk, d.above₇ n (k+1) (by omega),
        d.above₇ (n+1) (k+1) (by omega)]

theorem Kernels.wz₉ (d : Kernels L K D) : WZ t9 (G K) (X K) := by
  constructor
  · intro n
    simp only [G, Nat.cast_zero, add_zero, mul_assoc, d.initial₉, Q, t9]
    ring
  · intro n k hk
    rw [G, d.above₉ _ _ hk, mul_zero]
  · intro k
    simp [X]
  · intro n k
    rcases lt_trichotomy k n with hkn | rfl | hnk
    · have ht : (k:ℚ)+1 ≤ n := by exact_mod_cast hkn
      have he := polynomial₉ ht (d.quotient₉ n k hkn)
      simpa only [G, Nat.cast_succ, add_sub_cancel_right, X] using he
    · rw [d.diagonal₉]
      simp only [G, X, d.above₉ _ _ (Nat.lt_succ_self _), mul_zero, sub_zero, Q, h]
      ring
    · simp [G, X, d.above₉ _ _ hnk, d.above₉ n (k+1) (by omega),
        d.above₉ (n+1) (k+1) (by omega)]

theorem Kernels.extended (d : Kernels L K D) : Extension (H D) (X D) := by
  constructor
  · intro n
    rw [← d.wz₉.left n, H, G, d.zero_eq, Nat.cast_zero, neg_zero]
  · intro n i hin
    have ht : -(i:ℚ) ≤ n := le_trans (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have he := polynomial₉ ht (d.quotient₈ n i hin)
    simpa only [H, X, Nat.cast_succ, neg_add, sub_eq_add_neg] using he
  · intro n
    have hn : 2*(n:ℚ)+(-n)-h = n-h := by ring
    rw [H, hn, mul_assoc (Q _ _), d.diagonal₈, d.next₈]
    unfold h Q t8
    ring

/-! ### Deriving the Taylor input from the exact local products -/

private def T (j x a : R p) : Prop :=
  ∃ e : R p, x = 1 + (p:R p)*j*a + (p:R p)^2*e

variable {j x₀ x₁ a₀ a₁ : R p}

private theorem T.mul (h₀ : T j x₀ a₀) (h₁ : T j x₁ a₁) :
    T j (x₀*x₁) (a₀+a₁) := by
  obtain ⟨u,rfl⟩ := h₀
  obtain ⟨v,rfl⟩ := h₁
  refine ⟨u+v+(j*a₀+p*u)*(j*a₁+p*v), ?_⟩
  ring

private theorem T.inv (h₀ : T j x₀ a₀) : T j x₀⁻¹ (-a₀) := by
  obtain ⟨u,hx⟩ := id h₀
  have hu : IsUnit x₀ := by
    let t := (p:R p)*(j*a₀+p*u)
    have hz : t^4 = 0 := by
      unfold t
      rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
    refine isUnit_of_mul_eq_one x₀ (1-t+t^2-t^3) ?_
    rw [show x₀ = 1+t by rw [hx]; unfold t; ring]
    linear_combination -hz
  obtain ⟨v,hv⟩ := h₀.mul (show T j (1-(p:R p)*j*a₀) (-a₀) from ⟨0,by ring⟩)
  rw [add_neg_cancel, mul_zero, add_zero] at hv
  refine ⟨-x₀⁻¹*v, ?_⟩
  linear_combination (1-(p:R p)*j*a₀) * ZMod.inv_mul_of_unit _ hu - x₀⁻¹ * hv

private theorem T.prod (f g : ℕ → R p) (n : ℕ) (hf : ∀ i, T j (f i) (g i)) :
    T j (∏ i ∈ range n, f i) (∑ i ∈ range n, g i) := by
  induction n with
  | zero =>
    rw [prod_range_zero, sum_range_zero]
    exact ⟨0,by ring⟩
  | succ n ih =>
    rw [prod_range_succ, sum_range_succ]
    exact ih.mul (hf n)

def unitFactor (j z : R p) (i : ℕ) :=
  1 + ((p:R p)*j+(p:R p)^2*z)*((i:R p)+1)⁻¹

def oddFactor (j z : R p) (i : ℕ) :=
  1 + (2*(p:R p)*j+(p:R p)^2*z)*(2*(i:R p)+1)⁻¹

private theorem T.unitFactor' (j z : R p) (k : ℕ) :
    T j (∏ i ∈ range k, unitFactor j z i) (harmonic p k) := by
  refine T.prod _ _ _ fun i => ⟨z*((i:R p)+1)⁻¹, ?_⟩
  unfold unitFactor
  ring

private theorem T.oddFactor' (j z : R p) (k : ℕ) :
    T j (∏ i ∈ range k, oddFactor j z i) (∑ i ∈ range k, 2*(2*(i:R p)+1)⁻¹) := by
  refine T.prod _ _ _ fun i => ⟨z*(2*(i:R p)+1)⁻¹, ?_⟩
  unfold oddFactor
  ring

private theorem odd_harm (hp : p.Prime) (h5 : 5 < p) (k : ℕ) (hk : k < p) :
    (∑ i ∈ range k, 2*(2*(i:R p)+1)⁻¹) = 2*harmonic p (2*k) - harmonic p k := by
  induction k with
  | zero => simp [harmonic]
  | succ k ih =>
    have ht : ∀ i : ℕ, 0 < i → i < p → IsUnit (i:R p) := by
      intro i hi hi'
      apply (ZMod.isUnit_iff_coprime i _).mpr
      exact (hp.coprime_iff_not_dvd.mpr (fun hd => hi'.not_ge
        (Nat.le_of_dvd hi hd))).symm.pow_right 4
    have h₂ : IsUnit (2:R p) := by simpa using ht 2 (by omega) (by omega)
    have hₖ : IsUnit ((k:R p)+1) := by simpa using ht (k+1) (by omega) hk
    have hi : 2*(2*(k:R p)+1+1)⁻¹ = ((k:R p)+1)⁻¹ := by
      rw [show 2*(k:R p)+1+1 = 2*((k:R p)+1) by ring]
      apply (h₂.mul hₖ).mul_left_cancel
      rw [mul_left_comm, ZMod.mul_inv_of_unit _ (h₂.mul hₖ), mul_assoc,
          ZMod.mul_inv_of_unit _ hₖ]
    rw [sum_range_succ, ih (by omega), Nat.mul_succ]
    unfold harmonic
    rw [sum_range_succ _ (2*k+1), sum_range_succ _ (2*k), sum_range_succ _ k]
    push_cast
    linear_combination -hi

def blockProd (j z t u v w : R p) (i : ℕ) : R p :=
  (∏ k ∈ range i, unitFactor j z k) *
  ((∏ k ∈ range (i+1), oddFactor j t k) * (∏ k ∈ range (i+1), oddFactor j t k)) *
  ((∏ k ∈ range (i+1), unitFactor j u k) * (∏ k ∈ range (i+1), unitFactor j v k) *
    (∏ k ∈ range (i+1), unitFactor j w k))⁻¹

theorem block_taylor (hp : p.Prime) (h5 : 5 < p) (j z t u v w : R p)
    (i : ℕ) (hi : i < p/2) : ∃ δ : R p,
    weight₀ p i * blockProd j z t u v w i =
    weight₀ p i + (p:R p)*j*weight₁ p i + (p:R p)^2*δ := by
  have a := T.oddFactor' j t (i+1)
  rw [odd_harm hp h5 _ (by omega)] at a
  obtain ⟨δ,hδ⟩ := ((T.unitFactor' j z i).mul (a.mul a)).mul
    ((((T.unitFactor' j u (i+1)).mul (T.unitFactor' j v (i+1))).mul (T.unitFactor' j w (i+1))).inv)
  refine ⟨weight₀ p i * δ,?_⟩
  rw [blockProd, hδ, weight₁, show harmonic p (i+1) = harmonic p i + ((i:R p)+1)⁻¹ by
    unfold harmonic; rw [sum_range_succ]]
  ring

/-- A product description with p²-divisible shifts in the factors. The
variables t,u,v,w' allow any values of β and of the three signs in the row
formula. Only the leading shift z depends on the parameter α. -/
structure ProductData (α : ℕ) (w : Row p) : Prop extends ScaledData α w where
  products : ∀ r j, j ≤ half p (r+1) → ∃ z t u v w' : R p,
    ((α*p^r : ℕ) : R p) = 2*z ∧
    ∀ i < p/2, w.pos (r+2) (p*j+(i+1)) =
      w.pos (r+2) (p*j) * ((p : R p)*j+(p : R p)^2*z) *
      (weight₀ p i * blockProd j z t u v w' i)

theorem ProductData.localData (hp : p.Prime) (h5 : 5 < p) (d : ProductData α w) :
    LocalData α w (weight₀ p) (weight₁ p) := by
  refine ⟨d.toScaledData, ?_⟩
  intro r j hj
  obtain ⟨z,t,u,v,w',hz,hprod⟩ := d.products r j hj
  have ex : ∀ i, ∃ δ : R p, i < p/2 →
      weight₀ p i * blockProd j z t u v w' i =
      weight₀ p i + (p:R p)*j*weight₁ p i + (p:R p)^2*δ := by
    intro i
    by_cases hle : i < p/2
    · obtain ⟨e,he⟩ := block_taylor hp h5 j z t u v w' i hle
      exact ⟨e,fun _ => he⟩
    · exact ⟨0,fun h => False.elim (hle h)⟩
  choose δ hδ using ex
  refine ⟨z,δ,hz,?_⟩
  intro i hi
  rw [hprod i hi, hδ i hi]

/-- Conditional version using kernel ratios and exact short products instead
of WZ identities and Taylor estimates. The p-integral Bernoulli residue B
is supplied by the initial congruences. -/
theorem kernel_towers (hp : p.Prime) (h5 : 5 < p) (hr : 1 ≤ r)
    {v x y : Row p} {B : R p}
    (d : Kernels L K D)
    (rv : Represents (rightSide (V L)) v) (rx : Represents (rightSide (X K)) x)
    (ry : Represents (leftSide (X D)) y)
    (a : Aux p b (weight₀ p) (weight₁ p))
    (dv : ProductData 3 v) (dx : ProductData 5 x) (dy : ProductData 3 y)
    (initial : Conclusion p 1 (7*(6:R p)⁻¹*(p:R p)^3*B)) :
    Conclusion p r (7*(6:R p)⁻¹*(p:R p)^3*B) :=
  three_towers hp h5 hr d.wz₇ d.wz₉ d.extended rv rx ry a (dv.localData hp h5)
    (dx.localData hp h5) (dy.localData hp h5) initial

end
end Four.Tower

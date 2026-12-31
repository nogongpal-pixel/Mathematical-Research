module

public import MirrorPeriods.IndexExtra.Envelope
public import MirrorPeriods.Index.Scales

/-!
# Uniform bit budgets and degree bounds along the backward orbit
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

structure Small (a : ℕ) (f : Frac) : Prop where
  p : Tiny f.p a
  t : Tiny f.t a
  g : Tiny f.g a
  den : Tiny f.den a

variable {a b e : ℕ} {f : Frac} {x c : ℤ}

theorem Small.mono (s : Small a f) (h : a ≤ b) : Small b f :=
  ⟨s.p.mono h, s.t.mono h, s.g.mono h, s.den.mono h⟩

theorem small_start (hc : |c| ≤ 8) : Small 3 (startFrac c) := by
  have ht : Tiny (C c) 3 := tiny_C hc
  exact ⟨tiny_X.neg.mono (by decide), ht.mul (tiny_X.pow 2), ht, ht.mul tiny_X⟩

theorem Small.pull (s : Small a f) (hx : 1 ≤ x) (hu : x ≤ 2^b) :
    Small (2*a + 5*b + 3) (f.pull x) := by
  have h1 : Tiny (C x) b := tiny_C (abs_le.mpr (by omega))
  have h2 : Tiny (C (x - 1)) b := tiny_C (abs_le.mpr (by omega))
  have h3 : Tiny (C ((x - 1)^2)) (b*2) := by
    simpa only [map_pow] using h2.pow 2
  have hB : Tiny (f.B x) (a+2*b+1) := ((h1.mul s.t).sub (h3.mul s.p)).mono (by omega)
  have hW : Tiny (f.W x) (a+3*b+2) := ((h1.mul s.den).add (h2.mul hB)).mono (by omega)
  exact ⟨(s.p.mul s.den).mono (by omega), (hB.mul hW).mono (by omega),
    ((s.g.add (h2.mul s.den)).mul s.den).mono (by omega), (s.den.mul hW).mono (by omega)⟩

theorem syl_doubly {B : ℕ} (he : syl e ≤ 2^B) (i : ℕ) : syl (e+i) ≤ 2^(B*2^i) := by
  induction i with
  | zero => simpa using he
  | succ i ih =>
    have hg := syl_ge (e+i)
    rw [← add_assoc, syl, pow_succ, ← mul_assoc, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by omega : 0 ≤ syl (e+i)) ih 2)
    unfold next
    nlinarith

theorem fraction_small (hc : |c| ≤ 8) (he : e ≤ 2) (i : ℕ) :
    Small (16*(i+1)*2^i) (fraction c e i) := by
  induction i with
  | zero => exact (small_start hc).mono (by decide)
  | succ i ih =>
    have hu : syl e ≤ 2^3 := (syl_mono he).trans (by decide)
    have hl := syl_ge (e+i)
    rw [fraction]
    apply (ih.pull (by omega) (syl_doubly hu i)).mono
    rw [pow_succ]
    nlinarith [show 0 < (2 : ℕ)^i from by positivity]

/-- Degree scale and coefficient budget tracked by a single additive weight. -/
structure Weight (W L : ℕ) (p : ℤ[X]) : Prop where
  degree : p.natDegree ≤ 2*L
  size : Tiny p (W*L)

variable {W L K : ℕ} {p q : ℤ[X]}

theorem Weight.one (W : ℕ) : Weight W 0 1 := by
  exact ⟨by simp, tiny_one.mono (Nat.zero_le _)⟩

theorem Weight.mono (hp : Weight W L p) (h : L ≤ K) : Weight W K p :=
  ⟨hp.degree.trans (Nat.mul_le_mul_left _ h), hp.size.mono (Nat.mul_le_mul_left _ h)⟩

theorem Weight.mul (hp : Weight W L p) (hq : Weight W K q) : Weight W (L+K) (p*q) := by
  constructor
  · rw [mul_add]
    exact natDegree_mul_le_of_le hp.degree hq.degree
  rw [mul_add]
  exact hp.size.mul hq.size

theorem Weight.pow (hp : Weight W L p) (a : ℕ) : Weight W (L*a) (p^a) := by
  induction a with
  | zero => simpa using Weight.one W
  | succ a ih =>
    simpa only [pow_succ, mul_add, mul_one] using ih.mul hp

def rate (t : ℕ) := 32*(t+1)

theorem fraction_weight (hc : |c| ≤ 8) (he : e ≤ 2) {i t : ℕ} (hi : i ≤ t) :
    Weight (rate t) (2^i) (fraction c e i).p ∧
    Weight (rate t) (2^i) ((fraction c e i).p - (fraction c e i).g) ∧
    Weight (rate t) (2^i) (fraction c e i).den := by
  have hs := fraction_small hc he i
  have hd := low c e i
  have hu : 16*(i+1)*2^i + 1 ≤ rate t * 2^i := by
    unfold rate
    nlinarith [show 0 < (2 : ℕ)^i from by positivity]
  refine ⟨⟨hd.p, hs.p.mono (by omega)⟩, ⟨?_, (hs.p.sub hs.g).mono (by omega)⟩,
    ⟨hd.den, hs.den.mono (by omega)⟩⟩
  exact (natDegree_sub_le _ _).trans (max_le hd.p hd.g)

end MirrorPeriods.Index

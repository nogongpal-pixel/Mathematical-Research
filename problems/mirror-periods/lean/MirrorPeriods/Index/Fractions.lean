module

public import MirrorPeriods.Index.Relation
public import MirrorPeriods.Index.Charges

/-!
# Rational parametrization of every fixed number of backward steps
-/

@[expose] public section
namespace MirrorPeriods.Index

open Polynomial

structure Frac where
  p : ℤ[X]
  t : ℤ[X]
  g : ℤ[X]
  den : ℤ[X]

noncomputable def startFrac (c : ℤ) : Frac :=
  ⟨-X, C c * X^2, C c, C c * X⟩

noncomputable def Frac.B (f : Frac) (x : ℤ) :=
  C x * f.t - C ((x-1)^2) * f.p

noncomputable def Frac.W (f : Frac) (x : ℤ) :=
  C x * f.den + C (x-1) * f.B x

noncomputable def Frac.pull (f : Frac) (x : ℤ) : Frac :=
  ⟨f.p * f.den, f.B x * f.W x, (f.g + C (x-1) * f.den) * f.den, f.den * f.W x⟩

noncomputable def fraction (c : ℤ) (e : ℕ) : ℕ → Frac
  | 0 => startFrac c
  | i+1 => (fraction c e i).pull (syl (e+i))

structure Low (b : ℕ) (f : Frac) : Prop where
  p : f.p.natDegree ≤ b
  t : f.t.natDegree ≤ b
  g : f.g.natDegree ≤ b
  den : f.den.natDegree ≤ b

theorem low_start (c : ℤ) : Low 2 (startFrac c) := by
  constructor
  all_goals simp only [startFrac, natDegree_neg, natDegree_X, natDegree_C]
  all_goals first | omega | exact (natDegree_C_mul_le _ _).trans (by simp)

variable {f : Frac} {b : ℕ} {x c h u : ℤ}

theorem Low.pull (hb : Low b f) (x : ℤ) : Low (b*2) (f.pull x) := by
  have ht : (f.B x).natDegree ≤ b :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hb.t)
      ((natDegree_C_mul_le _ _).trans hb.p))
  have hw : (f.W x).natDegree ≤ b :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hb.den)
      ((natDegree_C_mul_le _ _).trans ht))
  rw [mul_two]
  exact ⟨natDegree_mul_le_of_le hb.p hb.den, natDegree_mul_le_of_le ht hw,
    natDegree_mul_le_of_le ((natDegree_add_le _ _).trans
      (max_le hb.g ((natDegree_C_mul_le _ _).trans hb.den))) hb.den,
    natDegree_mul_le_of_le hb.den hw⟩

theorem low (c : ℤ) (e i : ℕ) : Low (2*2^i) (fraction c e i) := by
  induction i with
  | zero => simpa only [pow_zero, mul_one, fraction] using low_start c
  | succ i ih => simpa only [fraction, pow_succ, ← mul_assoc] using ih.pull (syl (e+i))

def charge (x : ℤ) (v : State) := (x-1)*v.t

structure Represents (h u : ℤ) (f : Frac) (x : ℤ) (v : State) : Prop where
  unit : InvertibleMod h (eval u f.den)
  p : eval u f.p ≡ eval u f.den * v.P [ZMOD h]
  t : eval u f.t ≡ eval u f.den * charge x v [ZMOD h]
  g : eval u f.g ≡ eval u f.den * v.g [ZMOD h]

variable {v : State}

theorem represents_start (hp : h ∣ c*v.P+1) (hg : h ∣ charge x v * v.g - 1) :
    Represents h (charge x v) (startFrac c) x v := by
  have hz : c*v.P ≡ -1 [ZMOD h] := Int.modEq_iff_dvd.mpr (by
    convert dvd_neg.mpr hp using 1
    ring)
  have hm := Int.modEq_iff_dvd.mpr hg
  have hu : InvertibleMod h c := ⟨-v.P, by simpa using hz.neg⟩
  constructor
  all_goals simp only [startFrac, eval_neg, eval_X, eval_mul, eval_pow, eval_C]
  · exact hu.mul ⟨v.g, hm.symm⟩
  · simpa only [mul_right_comm c, neg_one_mul] using hz.symm.mul_right (charge x v)
  · rw [sq, mul_assoc]
  simpa only [mul_one, mul_assoc] using hm.mul_left c

theorem Represents.B (hv : Represents h u f x (step v x)) :
    eval u (f.B x) ≡ eval u f.den * charge (next x) v [ZMOD h] := by
  simp only [Frac.B, eval_sub, eval_mul, eval_C]
  apply ((hv.t.mul_left x).sub (hv.p.mul_left ((x-1)^2))).trans
  simp only [charge, next, step, Int.ModEq]
  congr 1
  ring

def shift (x : ℤ) (v : State) := x * extra v.t x

theorem Represents.W (hv : Represents h u f x (step v x)) :
    eval u (f.W x) ≡ eval u f.den * shift x v [ZMOD h] := by
  simp only [Frac.W, eval_add, eval_mul, eval_C]
  apply ((hv.B.mul_left (x-1)).add_left _).trans
  simp only [charge, next, shift, extra, Int.ModEq]
  congr 1
  ring

theorem Represents.pull (hv : Represents h u f x (step v x))
    (hu : InvertibleMod h (step v x).P) :
    Represents h u (f.pull x) (next x) v := by
  have hl : InvertibleMod h (shift x v) := by
    rw [show (step v x).P = shift x v * v.P by simp only [shift, step]; ring] at hu
    exact hu.left
  constructor
  all_goals simp only [Frac.pull, eval_mul, eval_add, eval_C]
  · exact hv.unit.mul ((hv.unit.mul hl).congr hv.W)
  · refine ((hv.p.mul_right _).trans ?_).trans ((hv.W.mul_left _).mul_right _).symm
    simp only [Int.ModEq, step, shift]
    congr 1
    ring
  · exact (hv.B.mul_right _).trans (by rw [mul_right_comm])
  refine (((hv.g.add_right ((x-1)*eval u f.den)).mul_right _).trans ?_).trans
    ((hv.W.mul_left _).mul_right _).symm
  simp only [Int.ModEq, step, shift]
  congr 1
  ring

end MirrorPeriods.Index

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite energy argument for the midpoint.  Geometric input is kept as data.
    Graph edges are oriented once. Extra vertices of a common refinement have
    their own domain, potentially larger than the original set of sites. -/
noncomputable section
open Finset
namespace K3.Energy

structure Graph where
  n : ℕ
  m : ℕ
  src : Fin m → Fin n
  dst : Fin m → Fin n
  w : Fin m → ℝ
  positive : ∀ e, 0 < w e

namespace Graph

def jump (g : Graph) (d : Fin g.n → ℝ) (e : Fin g.m) : ℝ :=
  d (g.src e) - d (g.dst e)

def div (g : Graph) (q : Fin g.m → ℝ) (x : Fin g.n) : ℝ :=
  ∑ e, ((if g.src e = x then q e else 0) - (if g.dst e = x then q e else 0))

def energy (g : Graph) (d : Fin g.n → ℝ) : ℝ :=
  ∑ e, g.w e * (g.jump d e) ^ 2

def cost (g : Graph) (q : Fin g.m → ℝ) : ℝ :=
  ∑ e, (q e)^2 / g.w e

def lap (g : Graph) (d : Fin g.n → ℝ) : Fin g.n → ℝ :=
  g.div (fun e => g.w e * g.jump d e)

end Graph

/-- Two polygons with a common cyclic normal refinement. Edge vectors may vanish. -/
structure Fan where
  n : ℕ
  next : Equiv.Perm (Fin n)
  a : Fin n → ℝ × ℝ
  b : Fin n → ℝ × ℝ
  parallel : ∀ i,
    ((a (next i)).1 - (a i).1) * ((b (next i)).2 - (b i).2) =
    ((a (next i)).2 - (a i).2) * ((b (next i)).1 - (b i).1)

def det (a b : ℝ × ℝ) := a.1 * b.2 - a.2 * b.1

def Fan.areaDiff (s : Fan) : ℝ :=
  (∑ i, (det (s.a i) (s.a (s.next i) - s.a i) -
          det (s.b i) (s.b (s.next i) - s.b i))) / 2

def Fan.out (s : Fan) : ℝ :=
  ∑ i, det (s.a i - s.b i)
    ((s.a (s.next i) - s.a i) + (s.b (s.next i) - s.b i))

/-- Local geometric compatibility at each vertex plus edge subdivisions.
    The fine weights account for both diagrams. The reciprocal sum condition
    allows dropping nonnegative contributions from the second diagram. -/
structure Refinement (g : Graph) (d r : Fin g.n → ℝ) where
  fine : Graph
  D : Fin fine.n → ℝ
  fan : Fin fine.n → Fan
  localFlux : ∀ i, fine.lap D i = (fan i).out
  pairing : (∑ i, D i * (fan i).areaDiff) = ∑ x, d x * r x
  pieces : Fin g.m → Finset (Fin fine.m)
  separate : Set.PairwiseDisjoint (↑(univ : Finset (Fin g.m))) pieces
  telescope : ∀ e, g.jump d e = ∑ j ∈ pieces e, fine.jump D j
  capacity : ∀ e, g.w e * (∑ j ∈ pieces e, 1 / fine.w j) ≤ 1

/-- A flow whose divergence is a point source, up to an O(h²) distributed sink. -/
structure Probe (g : Graph) (x : Fin g.n) (h L C : ℝ) where
  flow : Fin g.m → ℝ
  sink : Fin g.n → ℝ
  balance : ∀ i, g.div flow i = (if i = x then 1 else 0) + sink i
  size : ∀ i, |sink i| ≤ C * h^2
  resistance : g.cost flow ≤ (C * L)^2

/-- h is the mesh, L the square root of the logarithm, and C a common constant.
    No estimate on the midpoint itself or the total energy is assumed. -/
structure Witness (h L C δm : ℝ) where
  c0 : 0 ≤ C
  l1 : 1 ≤ L
  g : Graph
  m : Fin g.n
  b : Fin g.n
  d : Fin g.n → ℝ
  midpoint : d m = δm
  anchor : |d b| ≤ C * h^2
  mean : ℝ
  poincare : h^2 * (∑ x, |d x - mean|) ≤ C * Real.sqrt (g.energy d)
  R : Fin g.n → ℝ
  mass : ∑ x, R x = 0
  geometry : Refinement g d R
  corr : Fin g.m → ℝ
  rem : Fin g.n → ℝ
  split : ∀ x, R x = g.div corr x + rem x
  residual : ∀ x, |rem x| ≤ C * h^4
  dissipation : g.cost corr ≤ (C * h^2)^2
  sourceM : Probe g m h L C
  sourceB : Probe g b h L C

def Certificate (h L C δm : ℝ) : Prop := Nonempty (Witness h L C δm)

theorem Graph.green (g : Graph) (d : Fin g.n → ℝ) (q : Fin g.m → ℝ) :
    (∑ x, d x * g.div q x) = ∑ e, g.jump d e * q e :=
  calc
    _ = ∑ e, ∑ x, d x *
       ((if g.src e = x then q e else 0) - (if g.dst e = x then q e else 0)) :=
      (sum_congr rfl (fun x _ => mul_sum _ _ _)).trans sum_comm
    _ = _ := by simp [mul_sub, sum_sub_distrib, mul_ite, Graph.jump, sub_mul]

theorem Graph.energy_nonneg (g : Graph) (d : Fin g.n → ℝ) :
    0 ≤ g.energy d :=
  sum_nonneg fun i _ => mul_nonneg (g.positive i).le (sq_nonneg _)

theorem Graph.cs (g : Graph) (d : Fin g.n → ℝ) (q : Fin g.m → ℝ)
    (B : ℝ) (b : 0 ≤ B) (hq : g.cost q ≤ B^2) :
    |∑ x, d x * g.div q x| ≤ Real.sqrt (g.energy d) * B :=
  have aux : (∑ e, g.jump d e * q e)^2 ≤ g.energy d * g.cost q :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ => mul_nonneg (g.positive i).le (sq_nonneg (g.jump d i)))
      (fun i _ => div_nonneg (sq_nonneg (q i)) (g.positive i).le)
      (fun i _ => Eq.le (by
        have hw := (g.positive i).ne'
        field_simp))
  have hsq := aux.trans (mul_le_mul_of_nonneg_left hq (g.energy_nonneg d))
  calc
    _ = |∑ e, g.jump d e * q e| := congrArg abs (g.green d q)
    _ = _ := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt hsq
    _ = _ := (Real.sqrt_mul (g.energy_nonneg d) _).trans
       (congrArg (Real.sqrt (g.energy d) * ·) (Real.sqrt_sq b))

theorem Graph.centered (g : Graph) (d : Fin g.n → ℝ) (q : Fin g.m → ℝ)
    (a : ℝ) :
    (∑ x, (d x - a) * g.div q x) = ∑ x, d x * g.div q x :=
  (g.green (fun x => d x - a) q).trans
    ((sum_congr rfl (fun _ _ => congrArg (· * _) (sub_sub_sub_cancel_right _ _ _))).trans
    (g.green d q).symm)

theorem weighted_remainder {n : ℕ} (u b : Fin n → ℝ) (B : ℝ) (hb : ∀ i, |b i| ≤ B) :
    |∑ i, u i * b i| ≤ (∑ i, |u i|) * B :=
  calc
    _ ≤ ∑ i, |u i * b i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * B :=
      sum_le_sum fun i _ =>
        (abs_mul (u i) (b i)).le.trans (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _))
    _ = _ := (sum_mul _ _ _).symm

theorem cross_identity (a b A B : ℝ × ℝ)
    (h : (A.1 - a.1) * (B.2 - b.2) = (A.2 - a.2) * (B.1 - b.1)) :
    det (a - b) ((A - a) + (B - b)) =
      (det a (A - a) - det b (B - b)) + (det A B - det a b) := by
  simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  linarith only [h]

theorem Fan.balance (s : Fan) : s.out = 2 * s.areaDiff :=
  let D (i : Fin s.n) := det (s.a i) (s.b i)
  have vanish : (∑ i, (D (s.next i) - D i)) = 0 :=
    by rw [sum_sub_distrib, Equiv.sum_comp s.next D, sub_self]
  calc
    _ = ∑ i, ((det (s.a i) (s.a (s.next i) - s.a i) -
                det (s.b i) (s.b (s.next i) - s.b i)) + (D (s.next i) - D i)) :=
      sum_congr rfl (fun i _ => cross_identity _ _ _ _ (s.parallel i))
    _ = _ := by rw [sum_add_distrib, vanish, add_zero, Fan.areaDiff, mul_div_cancel₀ _ two_ne_zero]

theorem Graph.lap_pair (g : Graph) (d : Fin g.n → ℝ) :
    g.energy d = ∑ x, d x * g.lap d x :=
  calc
    _ = ∑ e, g.jump d e * (g.w e * g.jump d e) :=
      sum_congr rfl (fun i _ => by ring)
    _ = _ := (g.green d _).symm

theorem Refinement.balance {g : Graph} {d r : Fin g.n → ℝ} (R : Refinement g d r) :
    R.fine.energy R.D = 2 * ∑ x, d x * r x :=
  calc
    _ = ∑ i, R.D i * R.fine.lap R.D i := R.fine.lap_pair _
    _ = 2 * ∑ i, R.D i * (R.fan i).areaDiff := by
      simp only [R.localFlux, Fan.balance, mul_sum, mul_left_comm (2 : ℝ)]
    _ = _ := congrArg (2 * ·) R.pairing

theorem Refinement.contract {g : Graph} {d r : Fin g.n → ℝ} (R : Refinement g d r)
    (e : Fin g.m) : g.w e * g.jump d e ^ 2 ≤
      ∑ j ∈ R.pieces e, R.fine.w j * R.fine.jump R.D j ^ 2 :=
  let f (i : Fin R.fine.m) := R.fine.w i * R.fine.jump R.D i ^ 2
  let a := ∑ j ∈ R.pieces e, 1 / R.fine.w j
  let b := ∑ j ∈ R.pieces e, f j
  have h0 : ∀ j, 0 ≤ f j := fun j => mul_nonneg (R.fine.positive j).le (sq_nonneg _)
  have hcs : (∑ i ∈ R.pieces e, R.fine.jump R.D i)^2 ≤ a * b :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => div_nonneg zero_le_one (R.fine.positive i).le)
      (fun i _ => h0 i)
      (fun i _ => Eq.le (by
        have hw := (R.fine.positive i).ne'
        change _ = 1 / R.fine.w i * (R.fine.w i * _ ^ 2)
        field_simp))
  calc
    _ = g.w e * (∑ i ∈ R.pieces e, R.fine.jump R.D i)^2 :=
      congrArg (g.w e * · ^ 2) (R.telescope e)
    _ ≤ g.w e * (a * b) := mul_le_mul_of_nonneg_left hcs (g.positive e).le
    _ = g.w e * a * b := (mul_assoc _ _ _).symm
    _ ≤ b := (mul_le_mul_of_nonneg_right (R.capacity e)
      (sum_nonneg fun i _ => h0 i)).trans_eq (one_mul b)

theorem Refinement.stable {g : Graph} {d r : Fin g.n → ℝ} (R : Refinement g d r) :
    g.energy d ≤ 2 * ∑ x, d x * r x :=
  let f (i : Fin R.fine.m) := R.fine.w i * R.fine.jump R.D i ^ 2
  calc
    _ ≤ ∑ e, ∑ i ∈ R.pieces e, f i := sum_le_sum (fun e _ => R.contract e)
    _ = ∑ i ∈ univ.biUnion R.pieces, f i := (sum_biUnion R.separate).symm
    _ ≤ R.fine.energy R.D := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (R.fine.positive i).le (sq_nonneg _))
    _ = _ := R.balance

variable {h L C δm : ℝ}

theorem Witness.energy_bound (p : Witness h L C δm) :
    Real.sqrt (p.g.energy p.d) ≤ 2 * (C + C*C) * h^2 :=
  let u (i : Fin p.g.n) := p.d i - p.mean
  have link : (∑ x, p.d x * p.R x) = (∑ x, u x * p.g.div p.corr x) + ∑ x, u x * p.rem x :=
    calc
      _ = ∑ x, (p.d x - p.mean) * p.R x := by
        simp [sub_mul, sum_sub_distrib, ← mul_sum, p.mass]
      _ = _ := by simp [p.split, mul_add, sum_add_distrib, u]
  have hflow := (congrArg abs (p.g.centered p.d p.corr p.mean)).le.trans
    (p.g.cs p.d p.corr (C * h^2) (mul_nonneg p.c0 (sq_nonneg h)) p.dissipation)
  have hrem := weighted_remainder u p.rem _ p.residual
  have hpay := mul_le_mul_of_nonneg_right p.poincare (mul_nonneg p.c0 (sq_nonneg h))
  have hmain : Real.sqrt (p.g.energy p.d) * Real.sqrt (p.g.energy p.d)
      ≤ 2 * (C + C*C) * h^2 * Real.sqrt (p.g.energy p.d) := by
    linarith only [p.geometry.stable, link, (le_abs_self _).trans hflow,
      (le_abs_self _).trans hrem, hpay, Real.mul_self_sqrt (p.g.energy_nonneg p.d)]
  if hx : Real.sqrt (p.g.energy p.d) = 0 then
    hx.le.trans (mul_nonneg
      (mul_nonneg (zero_le_two) (add_nonneg p.c0 (mul_nonneg p.c0 p.c0))) (sq_nonneg h))
  else
    le_of_mul_le_mul_right hmain (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx))

theorem Witness.point_bound (p : Witness h L C δm) {x : Fin p.g.n}
    (probe : Probe p.g x h L C) :
    |p.d x - p.mean| ≤ (C + C*C) * L * Real.sqrt (p.g.energy p.d) :=
  let u (i : Fin p.g.n) := p.d i - p.mean
  have link : (∑ i, u i * p.g.div probe.flow i) = u x + ∑ i, u i * probe.sink i :=
    by simp [probe.balance, mul_add, mul_ite, sum_add_distrib]
  have hflow := (congrArg abs (link.symm.trans
       (p.g.centered p.d probe.flow p.mean))).le.trans
    (p.g.cs p.d probe.flow (C * L) (mul_nonneg p.c0 (zero_le_one.trans p.l1))
      probe.resistance)
  have hsink := weighted_remainder u probe.sink _ probe.size
  have hpay := mul_le_mul_of_nonneg_right p.poincare p.c0
  have hlarge := le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg p.c0 (Real.sqrt_nonneg (p.g.energy p.d))) p.c0) p.l1
  have tri : ∀ a b : ℝ, |a| ≤ |a+b| + |b| :=
    fun a b => calc
      _ = |a + b + -b| := congrArg abs (add_neg_cancel_right _ _).symm
      _ ≤ _ := (abs_add_le _ _).trans_eq (congrArg (|a+b| + ·) (abs_neg b))
  by linarith only [hflow, hsink, hpay, hlarge, tri (u x) (∑ i, u i * probe.sink i)]

theorem Witness.finish (p : Witness h L C δm) :
    |δm| ≤ (4 * (C + C*C)^2 + C) * h^2 * L :=
  have eBound := mul_le_mul_of_nonneg_left p.energy_bound
    (mul_nonneg (add_nonneg p.c0 (mul_nonneg p.c0 p.c0)) (zero_le_one.trans p.l1))
  have anchorL := le_mul_of_one_le_right (mul_nonneg p.c0 (sq_nonneg h)) p.l1
  have tri : |p.d p.m| ≤ |p.d p.m - p.mean| + |p.d p.b - p.mean| + |p.d p.b| :=
    calc
      _ = |p.d p.m - p.d p.b + p.d p.b| := congrArg abs (sub_add_cancel _ _).symm
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left
        ((abs_sub_le _ p.mean _).trans_eq
          (congrArg (|p.d p.m - p.mean| + ·) (abs_sub_comm _ _))) _)
  have tr := (congrArg abs p.midpoint).symm.le.trans tri
  by linarith only [tr, p.anchor, anchorL, eBound,
    p.point_bound p.sourceM, p.point_bound p.sourceB]

theorem bound {h L C δm : ℝ} (H : Certificate h L C δm) :
    |δm| ≤ (4 * (C + C*C)^2 + C) * h^2 * L :=
  Nonempty.elim H Witness.finish


end K3.Energy

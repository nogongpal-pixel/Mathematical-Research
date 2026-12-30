import K3.Energy
import Mathlib.Tactic.Positivity

/-! From local annular weights and routing to the finite energy hypotheses.
These arguments do not construct the weights or maps of the K3 grid. -/
noncomputable section
open Finset
namespace K3.Energy

/-- Shells run from the outside in. The logarithmic factor is normalized to i+1.
An edge is assigned once to one site. A profile value 1 models an unweighted
horizontal flux, g.w e a vertical flux proportional to the overlap. A profile
of zero lets the partition include edges not used by the flow. -/
structure Packing (g : Graph) (q : Fin g.m → ℝ) (h A : ℝ) (rate : ℕ → ℝ) where
  mesh : 0 < h
  nonneg : 0 ≤ A
  bands : ℕ
  radius : ℕ → ℝ
  positive : ∀ i ∈ range bands, 0 < radius i
  sites : ℕ → Finset (Fin g.n)
  cells : ℕ → Fin g.n → Finset (Fin g.m)
  prof : Fin g.m → ℝ
  partition : (range bands).biUnion (fun i => (sites i).biUnion (cells i)) = univ
  separate : Set.PairwiseDisjoint (↑(range bands))
    (fun i => (sites i).biUnion (cells i))
  internal : ∀ i ∈ range bands, Set.PairwiseDisjoint (↑(sites i)) (cells i)
  count : ∀ i ∈ range bands, ((sites i).card : ℝ) ≤ A * (radius i)^2 * (i + 1) / h^2
  profile : ∀ i ∈ range bands, ∀ x ∈ sites i,
    ∑ e ∈ cells i x, (prof e)^2 / g.w e ≤ A / (i + 1)
  edge : ∀ i ∈ range bands, ∀ x ∈ sites i, ∀ e ∈ cells i x,
    |q e| ≤ A * h / radius i * rate i * prof e

def residualRate (h : ℝ) (i : ℕ) : ℝ := h^2 / ((i : ℝ) + 1)^2

/-- Signed unit source flows for the individual sites. Sinks only have to
pair to the common mean. Aggregate congestion controls the variation. -/
structure Routing (g : Graph) (d : Fin g.n → ℝ) (h C mean : ℝ) where
  nonneg : 0 ≤ C
  paths : Fin g.n → Fin g.m → ℝ
  sink : Fin g.n → Fin g.n → ℝ
  balance : ∀ x y, g.div (paths x) y = (if y = x then 1 else 0) - sink x y
  meanPair : ∀ x, ∑ y, d y * sink x y = mean
  load : Fin g.m → ℝ
  dominate : ∀ e, h^2 * (∑ x, |paths x e|) ≤ load e
  budget : g.cost load ≤ C^2

variable {g : Graph} {q : Fin g.m → ℝ} {h A L C mean : ℝ} {rate : ℕ → ℝ}
  {d : Fin g.n → ℝ}

theorem Packing.site (p : Packing g q h A rate)
    (i : ℕ) (hi : i ∈ range p.bands) (x : Fin g.n) (hx : x ∈ p.sites i) :
    (∑ e ∈ p.cells i x, q e ^ 2 / g.w e) ≤
      (A * h / p.radius i * rate i)^2 * (A / (i + 1)) :=
  let K := A * h / p.radius i * rate i
  have le : ∀ e ∈ p.cells i x, q e ^ 2 / g.w e ≤ K^2 * (p.prof e ^ 2 / g.w e) :=
    fun e he => calc
      _ ≤ (K * p.prof e)^2 / g.w e := div_le_div_of_nonneg_right
        (sq_le_sq.mpr ((p.edge i hi x hx e he).trans (le_abs_self _))) (g.positive e).le
      _ = _ := by rw [mul_pow, mul_div_assoc]
  calc
    _ ≤ ∑ e ∈ p.cells i x, K^2 * (p.prof e ^ 2 / g.w e) := sum_le_sum le
    _ = K^2 * ∑ e ∈ p.cells i x, p.prof e ^ 2 / g.w e := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (p.profile i hi x hx) (sq_nonneg K)

theorem Packing.band (p : Packing g q h A rate)
    (i : ℕ) (hi : i ∈ range p.bands) :
    (∑ e ∈ (p.sites i).biUnion (p.cells i), q e ^ 2 / g.w e) ≤ A^4 * (rate i)^2 :=
  let W : ℝ := (A * h / p.radius i * rate i)^2 * (A / ((i : ℝ) + 1))
  have hW : 0 ≤ W := mul_nonneg (sq_nonneg _) (div_nonneg p.nonneg
    (add_nonneg (Nat.cast_nonneg _) zero_le_one))
  calc
    _ = ∑ x ∈ p.sites i, ∑ e ∈ p.cells i x, q e ^ 2 / g.w e :=
      sum_biUnion (p.internal i hi)
    _ ≤ ∑ _x ∈ p.sites i, W := sum_le_sum (p.site i hi)
    _ = (p.sites i).card * W := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (p.count i hi) hW).trans_eq (by
      have hh := p.mesh
      have hR := p.positive i hi
      unfold W
      field_simp)

theorem Packing.sum (p : Packing g q h A rate) :
    g.cost q ≤ A^4 * ∑ i ∈ range p.bands, (rate i)^2 :=
  let f := fun e => q e ^ 2 / g.w e
  calc
    _ = ∑ e ∈ (range p.bands).biUnion
        (fun i => (p.sites i).biUnion (p.cells i)), f e :=
      congrArg (fun s => ∑ e ∈ s, f e) p.partition.symm
    _ = ∑ i ∈ range p.bands, ∑ e ∈ (p.sites i).biUnion (p.cells i), f e :=
      sum_biUnion p.separate
    _ ≤ ∑ i ∈ range p.bands, A^4 * (rate i)^2 := sum_le_sum p.band
    _ = _ := (mul_sum _ _ _).symm

theorem Routing.row (r : Routing g d h C mean) (x : Fin g.n) :
    |d x - mean| ≤ ∑ e, |g.jump d e| * |r.paths x e| :=
  have link : (∑ y, d y * g.div (r.paths x) y) = d x - mean := by
    simp [r.balance, mul_sub, mul_ite, sum_sub_distrib, r.meanPair]
  calc
    _ = |∑ e, g.jump d e * r.paths x e| := congrArg abs (link.symm.trans (g.green d _))
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => abs_mul _ _)

theorem Routing.poincare (r : Routing g d h C mean) :
    h^2 * (∑ x, |d x - mean|) ≤ C * Real.sqrt (g.energy d) :=
  let q := fun e => if g.jump d e < 0 then -r.load e else r.load e
  have costeq : g.cost q = g.cost r.load := sum_congr rfl (fun i _ =>
    if he : g.jump d i < 0 then by simp [q, he] else by simp [q, he])
  have flow := g.cs d q C r.nonneg (costeq.le.trans r.budget)
  have matchq : ∀ e, |g.jump d e| * r.load e = g.jump d e * q e := fun e =>
    if he : g.jump d e < 0 then by simp [abs_of_neg he, q, he]
    else by simp [abs_of_nonneg (le_of_not_gt he), q, he]
  calc
    _ ≤ h^2 * ∑ x, ∑ e, |g.jump d e| * |r.paths x e| :=
       mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => r.row i) (sq_nonneg _)
    _ = h^2 * ∑ e, ∑ x, |g.jump d e| * |r.paths x e| := congrArg (h^2 * ·) sum_comm
    _ = ∑ e, |g.jump d e| * (h^2 * ∑ x, |r.paths x e|) :=
      (mul_sum _ _ _).trans (sum_congr rfl fun e _ => by rw [← mul_sum, mul_left_comm])
    _ ≤ ∑ e, |g.jump d e| * r.load e := sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left (r.dominate e) (abs_nonneg _)
    _ = ∑ e, g.jump d e * q e := sum_congr rfl (fun e _ => matchq e)
    _ = ∑ i, d i * g.div q i := (g.green d q).symm
    _ ≤ _ := ((le_abs_self _).trans flow).trans_eq (mul_comm _ _)

theorem inverse_fourth_le (x : ℝ) (hx : 0 ≤ x) :
    1 / (x + 1)^4 ≤ 2 * (1 / (x + 1) - 1 / (x + 1 + 1)) := by
  field_simp
  linarith only [hx, sq_nonneg x, pow_nonneg hx 3]

theorem rate_bound (h : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (residualRate h i)^2) ≤ 2 * h^4 :=
  let f (i : ℕ) := 1 / ((i : ℝ) + 1)
  have pt : ∀ i : ℕ, (residualRate h i)^2 ≤ h^4 * (2 * (f i - f (i+1))) :=
    fun i => calc
      _ = h^4 * (1 / ((i:ℝ)+1)^4) := by simp only [residualRate, div_pow, ← pow_mul, mul_one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [f, Nat.cast_add, Nat.cast_one] using inverse_fourth_le (i:ℝ) (Nat.cast_nonneg i))
        (by positivity)
  calc
    _ ≤ ∑ i ∈ range n, h^4 * (2 * (f i - f (i+1))) := sum_le_sum (fun i _ => pt i)
    _ = h^4 * (2 * (f 0 - f n)) := by rw [← mul_sum, ← mul_sum, sum_range_sub']
    _ ≤ h^4 * (2 * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (show 0 ≤ f n from one_div_nonneg.mpr (add_nonneg (Nat.cast_nonneg _) zero_le_one))).trans_eq (by simp [f])) zero_le_two) (by positivity)
    _ = _ := by ring

theorem Packing.dissipation (p : Packing g q h A (residualRate h)) (size : 2 * A^4 ≤ C^2) :
    g.cost q ≤ (C * h^2)^2 :=
  calc
    _ ≤ _ := p.sum
    _ ≤ A^4 * (2 * h^4) := mul_le_mul_of_nonneg_left (rate_bound h _) (by positivity)
    _ = 2 * A^4 * h^4 := by ring
    _ ≤ C^2 * h^4 := mul_le_mul_of_nonneg_right size (by positivity)
    _ = _ := by ring

theorem Packing.resistance (p : Packing g q h A (fun _ => 1))
    (size : A^4 * (p.bands : ℝ) ≤ (C * L)^2) :
    g.cost q ≤ (C * L)^2 := p.sum.trans (by simpa using size)

end K3.Energy

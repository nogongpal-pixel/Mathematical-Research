import K3.Cone
import K3.Midpoint
import K3.Dual

/-! Integrating the cone estimate against the actual K3 target measure.
The endpoint minimizers are those of the prescribed two finite diagrams.
The data below need no derivatives of a polyhedral area functional. -/

noncomputable section
open Posture Filter MeasureTheory Set Finset
namespace K3.Cone

local instance coneCardFact : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

variable {k : ℕ} {v : Point k → ℝ}

/-- A pointwise upper bound on a cell overlap yields the corresponding
bound on the full integral after summing both partitions. -/
theorem integral_le_pairing [NeZero k] (ht : NoTies v)
    {f : Boundary → ℝ} (hf : Integrable f μ)
    (h : ∀ a b, ∀ x ∈ cell v a ∩ cell weight b,
      f x ≤ (weight a - v a) - (weight b - v b)) :
    (∫ x, f x ∂μ) ≤ ∑ a, (weight a - v a) / 2 * residual v a := by
  have meas (w : Point k → ℝ) (a : Point k) : MeasurableSet (cell w a) := by
    rw [cell_scale]
    exact measurableSet_lagCell _ _
  rw [residual_overlap ht (fun a => weight a - v a), cell_integral ht hf]
  refine sum_le_sum fun a _ => ?_
  rw [← integral_indicator (meas v a), cell_integral (weight_noTies k) (hf.indicator (meas v a))]
  refine sum_le_sum fun b _ => ?_
  rw [setIntegral_indicator (meas v a), Set.inter_comm]
  refine (setIntegral_mono_on hf.integrableOn
    (integrable_const ((weight a - v a) - (weight b - v b)))
    ((meas v a).inter (meas weight b)) (h a b)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm, overlap]

/-- The coefficients q x may depend on the target chart containing x.
This permits adding different virtual labels on different facets. Each
cone has one fixed pair of slope labels. Only regions need measurability. -/
structure Incidence (v : Point k → ℝ) (α ι : Type) where
  q : Boundary → α → Boundary → ℝ
  d : α → ℝ
  emb : Point k → α
  change : ∀ i, d (emb i) = weight i - v i
  initial : ∀ x i, x ∈ cell v i → Active (q x) d 0 x (emb i)
  final : ∀ x i, x ∈ cell weight i → Active (q x) d 1 x (emb i)
  A : ι → α
  B : ι → α
  region : ι → Set Boundary
  measurable : ∀ e, MeasurableSet (region e)
  t : Boundary → ι → ℝ
  z : Boundary → ι → Boundary
  y : Boundary → ι → Boundary
  inside : ∀ x e, x ∈ region e → 0 < t x e ∧ t x e < 1
  affine : ∀ x e, x ∈ region e → ∀ i, q x i x =
    (1 - t x e) * q x i (z x e) + t x e * q x i (y x e)
  base : ∀ x e, x ∈ region e →
    Active (q x) d 0 (z x e) (A e) ∧ Active (q x) d 0 (z x e) (B e)
  apex : ∀ x e, x ∈ region e →
    Active (q x) d 1 (y x e) (A e) ∧ Active (q x) d 1 (y x e) (B e)
  separate : ∀ x e, x ∈ region e → ∀ f, x ∈ region f →
    Active (q x) d 0 (z x e) (A f) → Active (q x) d 0 (z x e) (B f) →
    Active (q x) d 1 (y x e) (A f) → Active (q x) d 1 (y x e) (B f) → e = f

variable {α ι : Type}


namespace Incidence

def jump (I : Incidence v α ι) (e : ι) := I.d (I.A e) - I.d (I.B e)
def paid (I : Incidence v α ι) (e : ι) := |I.jump e| * μ.real (I.region e)

theorem paid_nonneg (I : Incidence v α ι) (e : ι) : 0 ≤ I.paid e :=
  mul_nonneg (abs_nonneg _) measureReal_nonneg

variable [Fintype ι]

def total (I : Incidence v α ι) (x : Boundary) :=
  ∑ e, (I.region e).indicator (fun _ => |I.jump e|) x

theorem pointwise (I : Incidence v α ι) (a b : Point k) (x : Boundary)
    (hx : x ∈ cell v a ∩ cell weight b) :
    I.total x ≤ (weight a - v a) - (weight b - v b) := by
  classical
  let s := Finset.univ.filter (fun e => x ∈ I.region e)
  have hm (e : ι) (he : e ∈ s) : x ∈ I.region e := (Finset.mem_filter.mp he).2
  have hh := charge_at s I.A I.B (I.t x) (I.z x) (I.y x)
    (I.initial x a hx.1) (I.final x b hx.2)
    (fun e he => I.inside x e (hm e he)) (fun e he => I.affine x e (hm e he))
    (fun e he => I.base x e (hm e he)) (fun e he => I.apex x e (hm e he))
    (fun e he f hf => I.separate x e (hm e he) f (hm f hf))
  simpa only [total, jump, s, Finset.sum_filter, Set.indicator, I.change] using hh

theorem integrated [NeZero k] (I : Incidence v α ι) (ht : NoTies v) :
    ∑ e, I.paid e ≤ ∑ a, (weight a - v a) / 2 * residual v a := by
  have hi (e : ι) (_ : e ∈ Finset.univ) :
      Integrable ((I.region e).indicator (fun _ => |I.jump e|)) μ :=
    (integrable_const _).indicator (I.measurable e)
  have hh : Integrable I.total μ := integrable_finsetSum _ hi
  refine le_trans (le_of_eq ?_) (integral_le_pairing ht hh I.pointwise)
  unfold total
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun e _ => by
    rw [integral_indicator_const _ (I.measurable e), smul_eq_mul, mul_comm, paid]

end Incidence


/-- Subdivisions are indexed by fixed fractions of the original dual segment.
Length and area are in the normalization of the target probability measure.
Zero-jump edges may use the empty set of pieces. -/
structure Subdivision (g : Energy.Graph) (label : Fin g.n ≃ Point k)
    (I : Incidence v α ι) where
  pieces : Fin g.m → Finset ι
  separate : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin g.m))) pieces
  fraction : ι → ℝ
  nonneg : ∀ e, ∀ j ∈ pieces e, 0 ≤ fraction j
  lengths : ∀ e, ∑ j ∈ pieces e, fraction j ≤ 1
  telescope : ∀ e, 2 * g.jump (difference v label) e = ∑ j ∈ pieces e, I.jump j
  area : ∀ e, ∀ j ∈ pieces e, g.w e * |I.jump j| ≤ 8 * fraction j * μ.real (I.region j)

namespace Subdivision
variable {g : Energy.Graph} {label : Fin g.n ≃ Point k} {I : Incidence v α ι}

/-- In full-cost units the jump is twice the jump of the half-cost potential.
A factor of two comes from triangle area, another from probability normalization. -/
theorem edge (S : Subdivision g label I) (e : Fin g.m) :
    g.w e * (g.jump (difference v label) e)^2 ≤ 2 * ∑ j ∈ S.pieces e, I.paid j := by
  have aux (j : ι) (hj : j ∈ S.pieces e) :
      I.jump j ^ 2 ≤ S.fraction j * (8 * I.paid j / g.w e) := by
    rw [← mul_div_assoc, le_div_iff₀ (g.positive e), Incidence.paid, ← sq_abs]
    have h := mul_le_mul_of_nonneg_right (S.area e j hj) (abs_nonneg (I.jump j))
    linarith only [h]
  have hp (j : ι) (_ : j ∈ S.pieces e) :
      0 ≤ 8 * I.paid j / g.w e :=
    div_nonneg (mul_nonneg (by norm_num) (I.paid_nonneg j)) (g.positive e).le
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (S.pieces e) (S.nonneg e) hp aux
  have h := hc.trans (mul_le_of_le_one_left (sum_nonneg hp) (S.lengths e))
  rw [← S.telescope, ← Finset.sum_div, ← mul_sum, le_div_iff₀ (g.positive e)] at h
  linarith only [h]

theorem stable [NeZero k] [Fintype ι] (S : Subdivision g label I) (ht : NoTies v) :
    g.energy (difference v label) ≤
      2 * ∑ i, difference v label i * residual v (label i) := by
  classical
  have h := I.integrated ht
  rw [← Equiv.sum_comp label (fun a => (weight a - v a) / 2 * residual v a)] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h zero_le_two)
  calc
    _ ≤ ∑ e, 2 * ∑ j ∈ S.pieces e, I.paid j := sum_le_sum (fun e _ => S.edge e)
    _ = 2 * ∑ j ∈ Finset.univ.biUnion S.pieces, I.paid j := by
      rw [← mul_sum, Finset.sum_biUnion S.separate]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => I.paid_nonneg j))
      zero_le_two

end Subdivision
end K3.Cone


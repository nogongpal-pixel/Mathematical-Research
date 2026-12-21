import LadderBox.GapSupport

/-!
# Polynomial representation of the normalized ladder denominators

The positive number τ is t₀ / x. The other t's use zero-based indexing.
Equal supports are combined by summing their coefficients.
-/

namespace LadderBox.OrderedGaps

open Finset

structure Sector (n : ℕ) where
  k : ℕ
  p : ℕ
  hkp : k ≤ p
  hpn : p ≤ n
  τ : ℝ
  t : Fin n → ℝ
  hτ : 0 < τ
  ht : ∀ i, 0 < t i

variable {n : ℕ} (r : Sector n) (i : Fin n)

def Sector.weight (r : Sector n) (s : Source n) : ℝ :=
  match s with
  | .base => r.τ
  | .u j | .v j | .uv j => r.t j

theorem Sector.weight_pos (s : Source n) : 0 < r.weight s := by
  cases s <;> simp [weight, r.hτ, r.ht]

noncomputable def Sector.normalized (r : Sector n) (i : Fin n) (s : Source n) : ℝ :=
  r.weight s / r.weight (mainTerm r.k r.p i)

theorem Sector.normalized_pos (s : Source n) : 0 < r.normalized i s :=
  div_pos (r.weight_pos _) (r.weight_pos _)

def Sector.rest (r : Sector n) (i : Fin n) : Finset (Source n) :=
  (sources i).erase (mainTerm r.k r.p i)

noncomputable def Sector.poly (r : Sector n) (i : Fin n) : GapPolynomial (Gap n) where
  terms := (r.rest i).image (support r.k r.p i)
  coeff D := ∑ s ∈ r.rest i with support r.k r.p i s = D, r.normalized i s
  nonempty _ hD :=
    (mem_image.mp hD).elim fun _ hs => nonempty_iff_ne_empty.mpr fun h =>
      (mem_erase.mp hs.1).1 ((support_empty r.hkp (mem_erase.mp hs.1).2).mp (hs.2.trans h))
  nonneg _ _ := sum_nonneg fun s _ => (r.normalized_pos i s).le

theorem Sector.poly_sum (f : Finset (Gap n) → ℝ) :
    ∑ D ∈ (r.poly i).terms, (r.poly i).coeff D * f D =
      ∑ s ∈ r.rest i, r.normalized i s * f (support r.k r.p i s) :=
  calc
    _ = ∑ D ∈ (r.poly i).terms, ∑ s ∈ r.rest i with support r.k r.p i s = D,
          r.normalized i s * f (support r.k r.p i s) :=
      sum_congr rfl fun _ _ =>
        (sum_mul _ _ _).trans (sum_congr rfl fun s hs =>
          congrArg (fun X => r.normalized i s * f X) (mem_filter.mp hs).2.symm)
    _ = _ := sum_fiberwise_of_maps_to (fun _ hs => mem_image_of_mem _ hs) _

theorem Sector.eval_eq (y : Gap n → ℝ) (J : Finset (Gap n)) :
    (r.poly i).eval y J =
      ∑ s ∈ sources i, r.normalized i s * gapMonomial y J (support r.k r.p i s) :=
  have hm : support r.k r.p i (mainTerm r.k r.p i) = ∅ :=
    (support_empty r.hkp mainTerm_mem).mpr rfl
  have hc : r.normalized i (mainTerm r.k r.p i) = 1 :=
    div_self (r.weight_pos _).ne'
  by rw [GapPolynomial.eval, r.poly_sum i (gapMonomial y J),
    ← add_sum_erase (sources i) _ (mainTerm_mem (k := r.k) (p := r.p)), hc, hm,
    show gapMonomial y J ∅ = 1 by simp [gapMonomial], one_mul, Sector.rest]

/-- Hᵢ with uⱼ = exp(αⱼ / q) and vⱼ = exp(βⱼ / q). -/
noncomputable def Sector.H (r : Sector n) (α β : Fin n → ℝ) (q : ℝ) (i : Fin n) : ℝ :=
  r.τ + ∑ j ∈ Iic i, r.t j * (Real.exp (α j / q) + Real.exp (β j / q) +
    Real.exp (α j / q) * Real.exp (β j / q))

/-- The piecewise denominator from section 2. -/
noncomputable def Sector.D (r : Sector n) (α β : Fin n → ℝ) (q : ℝ) (i : Fin n) : ℝ :=
  if i.val < r.k then r.τ else r.t i * Real.exp (topExp α β i / q)

theorem Sector.H_eq (α β : Fin n → ℝ) (q : ℝ) :
    r.H α β q i = ∑ s ∈ sources i, r.weight s * Real.exp (exponent α β s / q) := by
  simp [sources_sum, H, weight, exponent, add_div, Real.exp_add, mul_add]

variable {g : Gap n → ℝ} (hg : ∀ a, 0 ≤ g a)

include hg in
theorem Sector.D_eq (q : ℝ) :
    r.D (position g false r.k) (position g true r.p) q i =
      r.weight (mainTerm r.k r.p i) *
        Real.exp (topExp (position g false r.k) (position g true r.p) i / q) :=
  if hi : i.val < r.k then
    have he : topExp (position g false r.k) (position g true r.p) i = 0 := by
      rw [topExp, ← posPath_sum _ _ hg, ← posPath_sum _ _ hg, (posPath_empty _ _).mpr hi,
        (posPath_empty _ _).mpr (hi.trans_le r.hkp), sum_empty, zero_add]
    by simp [D, hi, he, mainTerm, weight]
  else by
    by_cases hp : i.val < r.p <;> simp [D, mainTerm, hi, hp, weight]

include hg in
/-- Exact equality at the full corner. Both H and D are the physical
expressions with the ordered logarithmic positions reconstructed from gaps. -/
theorem Sector.ratio_eq (q : ℝ) :
    r.H (position g false r.k) (position g true r.p) q i /
      r.D (position g false r.k) (position g true r.p) q i =
    (r.poly i).eval (gapValue g q) univ := by
  rw [r.H_eq, r.D_eq i hg, r.eval_eq, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun s hs => by
    rw [← div_eq_mul_inv, normalized, monomial_full, support_sum hg _ _ hs, neg_sub,
      sub_div, Real.exp_sub, div_mul_div_comm]

end LadderBox.OrderedGaps

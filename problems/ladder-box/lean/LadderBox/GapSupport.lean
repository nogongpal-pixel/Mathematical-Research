import LadderBox.GapGeometry

/-!
# Exponents and squarefree supports of the four types of terms in Hᵢ
-/

namespace LadderBox.OrderedGaps

open Finset

inductive Source (n : ℕ)
  | base
  | u (j : Fin n)
  | v (j : Fin n)
  | uv (j : Fin n)
  deriving DecidableEq

variable {n : ℕ} {i j : Fin n} {k p : ℕ}

def sources (i : Fin n) : Finset (Source n) :=
  insert .base (((Iic i).image .u ∪ (Iic i).image .v) ∪ (Iic i).image .uv)

@[simp] theorem u_mem : Source.u j ∈ sources i ↔ j ≤ i := by simp [sources]
@[simp] theorem v_mem : Source.v j ∈ sources i ↔ j ≤ i := by simp [sources]
@[simp] theorem uv_mem : Source.uv j ∈ sources i ↔ j ≤ i := by simp [sources]
@[simp] theorem base_mem : Source.base ∈ sources i := by simp [sources]

/-- The term selected as Dᵢ. The order k ≤ p rules out a lone vᵢ. -/
def mainTerm (k p : ℕ) (i : Fin n) : Source n :=
  if i.val < k then .base else if i.val < p then .u i else .uv i

theorem mainTerm_mem : mainTerm k p i ∈ sources i := by
  unfold mainTerm
  split_ifs <;> simp

def side (b : Bool) (k : ℕ) (i : Fin n) (s : Source n) : Finset (Gap n) :=
  match s with
  | .base => posPath b k i
  | .u j => if b then posPath b k i else diffPath b k i j
  | .v j => if b then diffPath b k i j else posPath b k i
  | .uv j => diffPath b k i j

def support (k p : ℕ) (i : Fin n) (s : Source n) : Finset (Gap n) :=
  side false k i s ∪ side true p i s

theorem side_tag {a : Gap n} {b : Bool} {s : Source n} (h : a ∈ side b k i s) :
    a.1 = b := by
  cases s <;> cases b <;> simp [side, diffPath] at h <;> aesop

theorem side_disjoint (k p : ℕ) (i : Fin n) (s : Source n) :
    Disjoint (side false k i s) (side true p i s) :=
  disjoint_left.mpr fun _ ha hb => Bool.false_ne_true ((side_tag ha).symm.trans (side_tag hb))

theorem support_empty (hkp : k ≤ p) {s : Source n} (hs : s ∈ sources i) :
    support k p i s = ∅ ↔ s = mainTerm k p i := by
  cases s <;> simp only [base_mem, u_mem, v_mem, uv_mem] at hs <;>
    simp_all [support, side, posPath_empty, diffPath_empty, mainTerm] <;>
    split_ifs <;> simp <;> omega

/-- The four possible logarithmic exponents before division by Dᵢ. -/
def exponent (α β : Fin n → ℝ) (s : Source n) : ℝ :=
  match s with
  | .base => 0
  | .u j => α j
  | .v j => β j
  | .uv j => α j + β j

noncomputable def topExp (α β : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (α i) 0 + max (β i) 0

/-- The exact deficit of each exponent is a sum over a set of gaps.
The disjoint tags guarantee no repeated gap in a product. -/
theorem support_sum {g : Gap n → ℝ} (hg : ∀ a, 0 ≤ g a)
    (k p : ℕ) {s : Source n} (hs : s ∈ sources i) :
    ∑ a ∈ support k p i s, g a =
      topExp (position g false k) (position g true p) i -
      exponent (position g false k) (position g true p) s := by
  rw [support, sum_union (side_disjoint _ _ _ _)]
  cases s with
  | base => simp [side, posPath_sum _ _ hg, topExp, exponent]
  | u j => simp [side, posPath_sum _ _ hg, diffPath_sum _ _ hg (u_mem.mp hs),
      topExp, exponent, sub_add_eq_add_sub]
  | v j => simp [side, posPath_sum _ _ hg, diffPath_sum _ _ hg (v_mem.mp hs),
      topExp, exponent, add_sub_assoc]
  | uv j =>
    simp [side, diffPath_sum _ _ hg (uv_mem.mp hs), topExp, exponent]
    ring

theorem sources_sum (f : Source n → ℝ) (i : Fin n) :
    ∑ s ∈ sources i, f s =
      f .base + ∑ j ∈ Iic i, (f (.u j) + f (.v j) + f (.uv j)) :=
  have hd1 : Disjoint ((Iic i).image Source.u) ((Iic i).image Source.v) := by
    simp [disjoint_left]
  have hd2 : Disjoint ((Iic i).image Source.u ∪ (Iic i).image Source.v)
      ((Iic i).image Source.uv) := disjoint_union_left.mpr
        ⟨by simp [disjoint_left], by simp [disjoint_left]⟩
  by rw [sources, sum_insert (by simp), sum_union hd2, sum_union hd1,
    sum_image (g := Source.u) (fun _ _ _ _ h => Source.u.inj h),
    sum_image (g := Source.v) (fun _ _ _ _ h => Source.v.inj h),
    sum_image (g := Source.uv) (fun _ _ _ _ h => Source.uv.inj h),
    sum_add_distrib, sum_add_distrib]

end LadderBox.OrderedGaps

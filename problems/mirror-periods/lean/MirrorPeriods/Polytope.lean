module

public import MirrorPeriods.Coordinates

/-!
# The actual Minkowski sum controls the denominator in both charts
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Pointwise

namespace MirrorPeriods.Lattice
variable {α β ι : Type} {w : Wt α ι} {D : Set (ι → ℝ)} {P Q : Ring α}

theorem Supported.one (w : Wt α ι) (h : 0 ∈ D) : Supported w D 1 := by
  classical
  simp [Supported, coeff_one, h]

theorem Supported.add (hP : Supported w D P) (hQ : Supported w D Q) :
    Supported w D (P + Q) := fun k hk => by_contra fun h =>
    hk (by rw [map_add, not_ne_iff.mp (mt (hP k) h), not_ne_iff.mp (mt (hQ k) h), add_zero])

theorem Supported.monomial {k : α →₀ ℕ} (h : embed (w k) ∈ D) :
    Supported w D (MvPowerSeries.monomial k 1) := fun _ hk => (eq_of_coeff_monomial_ne_zero hk).symm ▸ h

theorem Supported.prod {s : Finset β} {f : β → Ring α} {E : β → Set (ι → ℝ)}
    (h : ∀ i ∈ s, Supported w (E i) (f i)) : Supported w (∑ i ∈ s, E i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Supported.one w (D := 0) (Set.mem_zero.mpr rfl)
  | @insert i s hi ih =>
    simpa only [sum_insert hi, prod_insert hi] using
      (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end MirrorPeriods.Lattice

namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables
variable {α β ι : Type} [Fintype α] [DecidableEq β]

def cell (v : α → ι → ℤ) (ρ : α → β) (i : β) : Set (ι → ℝ) :=
  convexHull ℝ (insert 0 ((fun x => embed (v x)) '' (row ρ i : Set α)))

theorem cell_zero (v : α → ι → ℤ) (ρ : α → β) (i : β) : 0 ∈ cell v ρ i :=
  subset_convexHull ℝ _ (Set.mem_insert _ _)

theorem in_cell (v : α → ι → ℤ) {ρ : α → β} {i : β} {x : α} (h : x ∈ row ρ i) :
    embed (v x) ∈ cell v ρ i := subset_convexHull ℝ _ (Set.mem_insert_of_mem _ ⟨x,h,rfl⟩)

variable [DecidableEq α]

theorem support_special (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    Supported (weight c v ρ j) (cell v ρ (ρ j)) (rowP c j (peers ρ j)) := by
  have hX : Supported (weight c v ρ j) (cell v ρ (ρ j)) (X j) :=
    Supported.monomial (by
      simpa only [weight_regular c v (self_not_mem ρ j)] using
        in_cell v (show j ∈ row ρ (ρ j) by simp))
  cases c with
  | naive =>
    refine ((Supported.one _ (cell_zero v ρ _)).sub
      (Supported.sum fun x hx => Supported.monomial ?_)).sub hX
    simpa only [weight_naive] using in_cell v (mem_row.mpr (mem_peers.mp hx).2)
  | trueMap =>
    rw [rowP, mul_add, mul_one, vars, mul_sum]
    refine (Supported.one _ (cell_zero v ρ _)).sub (hX.add (Supported.sum fun x hx => ?_))
    rw [X, X, monomial_mul_monomial, one_mul]
    exact Supported.monomial (by
      simpa only [weight_product v hx] using in_cell v (mem_row.mpr (mem_peers.mp hx).2))

variable [Fintype β]

def delta (v : α → ι → ℤ) (ρ : α → β) : Set (ι → ℝ) :=
  ∑ i, cell v ρ i

theorem support_regular (c : Chart) (v : α → ι → ℤ) {ρ : α → β} {j : α} {i : β}
    (hi : i ∈ others ρ j) :
    Supported (weight c v ρ j) (cell v ρ i) (1 - vars ℤ (row ρ i)) := by
  refine (Supported.one _ (cell_zero v ρ i)).sub
    (Supported.sum fun x hx => Supported.monomial ?_)
  have he : x ∉ peers ρ j := fun h =>
    mem_others.mp hi ((mem_row.mp hx).symm.trans (mem_peers.mp h).2)
  simpa only [weight_regular c v he] using in_cell v hx

theorem support_denom (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    Supported (weight c v ρ j) (delta v ρ) (denom c ρ j) := by
  have h := (support_special c v ρ j).mul
    (Supported.prod (s := others ρ j) fun _ hi => support_regular c v hi)
  simpa only [others, add_sum_erase univ _ (mem_univ (ρ j)), denom, delta] using h

end MirrorPeriods.Rows

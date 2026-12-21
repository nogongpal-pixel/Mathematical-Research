import Four.W4Independent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Interval.Finset.Nat

/-! # The coefficient maps for the projected weight-four systems

Keeping m = 192 columns selects the triple block. Keeping m = 240
retains both triples and doubles. The final three coordinates of the
image are zero for the ordinary system, or the extra three equations
for the extended system. -/
noncomputable section
namespace Four.WeightFour.Projection

open LinearMap Module
variable {K : Type*} [Field K] {m : ℕ}

def col (x : Fin m → K) (i : ℕ) : K := if h : i-1 < m then x ⟨i-1,h⟩ else 0

def cut (m : ℕ) (v : ℕ → K) (i : Fin m) : K := v (i.val+1)

theorem col_cut (v : ℕ → K) {i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    col (cut m v) i = v i := by
  simp [col, cut, show i-1 < m by omega, Nat.sub_add_cancel hi]

theorem col_large (x : Fin m → K) {i : ℕ} (hi : m < i) : col x i = 0 := by
  simp [col, show ¬ i-1 < m by omega]

theorem col_zero (x : Fin m → K) (h : ∀ i ∈ Finset.Icc 1 m, col x i = 0) : x = 0 := by
  ext i
  simpa [col] using h (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩)

theorem col_add (x y : Fin m → K) :
    col (x+y) = fun i => col x i + col y i := by
  funext i
  by_cases hi : i-1 < m <;> simp [col, hi]

theorem col_smul (a : K) (x : Fin m → K) :
    col (a • x) = fun i => a * col x i := by
  funext i
  by_cases hi : i-1 < m <;> simp [col, hi]

abbrev Equation := {r : Row // r ∈ elementary}

def system (K : Type*) [Field K] (m : ℕ) (e : Bool) :
    (Fin m → K) →ₗ[K] ((Equation → K) × K × K × K) where
  toFun x :=
    let v := col x
    (fun r => evalRow v r.1, if e then
      (4*v 232 - 2*v 240, 36*v 167 + 4*v 192 + 2*v 240,
       72*v 165 - 40*v 192 - 32*v 240) else 0)
  map_add' x y := by
    simp only [col_add, evalRow_add]
    refine Prod.ext rfl ?_
    cases e <;> simp
    exact ⟨by ring, by ring, by ring⟩
  map_smul' a x := by
    simp only [RingHom.id_apply, col_smul, evalRow_mul]
    refine Prod.ext rfl ?_
    cases e <;> simp
    exact ⟨by ring, by ring, by ring⟩

theorem system_ker (x : Fin m → K) (e : Bool) :
    x ∈ ker (system K m e) ↔ Holds (col x) ∧ (e = true → Extra (col x)) := by
  cases e <;> simp [mem_ker, system, Holds, Equation, Extra, funext_iff]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem entry_bounds {r : Row} (hr : r ∈ elementary) {t : ℕ × ℤ} (ht : t ∈ r) :
    1 ≤ t.1 ∧ t.1 ≤ 240 := by
  have h : elementary.all (fun s => s.all (fun z => decide (1 ≤ z.1 ∧ z.1 ≤ 240))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r hr) t ht)

theorem model_tail (A B C : K) {i : ℕ} (hi : 192 < i) (hi' : i ≤ 240) :
    model A B C 0 0 i = 0 := by
  have h : (List.range 48).all (fun j => witness187 (j+193) == 0 &&
      witness190 (j+193) == 0 && witness192 (j+193) == 0) = true := by decide +kernel
  have h' := List.all_eq_true.mp h (i-193) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel (show 193 ≤ i by omega), Bool.and_eq_true, beq_iff_eq] at h'
  simp [model, h'.1.1, h'.1.2, h'.2]

theorem system_cut (v : ℕ → K) (e : Bool) (h : Holds v) (he : e = true → Extra v)
    (ht : ∀ i, m < i → i ≤ 240 → v i = 0) :
    cut m v ∈ ker (system K m e) := by
  have agree : ∀ i, 1 ≤ i → i ≤ 240 → col (cut m v) i = v i := by
    intro i hi hi'
    rcases le_or_gt i m with il|ig
    · exact col_cut _ hi il
    · rw [col_large _ ig, ht i ig hi']
  rw [system_ker]
  constructor
  · intro r hr
    exact (evalRow_congr fun t ht' =>
      agree t.1 (entry_bounds hr ht').1 (entry_bounds hr ht').2).trans (h r hr)
  · intro he'
    unfold Extra
    rw [agree 232 (by decide) (by decide), agree 240 (by decide) (by decide),
      agree 167 (by decide) (by decide), agree 192 (by decide) (by decide),
      agree 165 (by decide) (by decide)]
    exact he he'

theorem model_extra (c e : K) :
    Extra (model (-6*c - 168*e) (-c - 8*e) (9*c) (-3*e) (9*e)) := by
  simp only [Extra, model232, model240, model167, model192, model165]
  exact ⟨by ring, by ring, by ring⟩

/-- Rank of the projected coefficient map on its first m columns. -/
def systemRank (K : Type*) [Field K] (m : ℕ) (e : Bool) :=
  finrank K (range (system K m e))

theorem rank_plus_nullity (K : Type*) [Field K] (m : ℕ) (e : Bool) :
    systemRank K m e + finrank K (ker (system K m e)) = m := by
  simpa only [finrank_pi, Fintype.card_fin] using
    (system K m e).finrank_range_add_finrank_ker

end Four.WeightFour.Projection
end

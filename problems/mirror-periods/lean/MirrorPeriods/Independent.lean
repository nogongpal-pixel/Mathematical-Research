module

public import MirrorPeriods.Row

/-!
# Products of series on disjoint rows

A row has a prescribed coefficient on its labels and vanishes on
monomials involving other labels. Under multiplication, the antidiagonal
has exactly one potentially nonzero summand.
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace MirrorPeriods.Variables
open MirrorPeriods.Lattice

variable {α β : Type} [DecidableEq α] {T U : Finset α}
variable {F G : QRing α} {a b : Exp α → ℚ}

structure Local (T : Finset α) (F : QRing α) (a : Exp α → ℚ) : Prop where
  coeffs : ∀ k, coeff k F = if k.support ⊆ T then a k else 0
  eq : ∀ k l : Exp α, (∀ i ∈ T, k i = l i) → a k = a l

theorem split_unique (hd : Disjoint T U) {x y : Exp α}
    (hx : x.support ⊆ T) (hy : y.support ⊆ U) :
    ((x+y).filter (· ∈ T), (x+y).filter (· ∉ T)) = (x,y) := by
  ext i
  all_goals have hy' : i ∈ T → y i = 0 := fun h =>
    Finsupp.notMem_support_iff.mp (fun hi => disjoint_left.mp hd h (hy hi))
  all_goals have hx' : i ∉ T → x i = 0 := fun h =>
    Finsupp.notMem_support_iff.mp (fun hi => h (hx hi))
  all_goals by_cases h : i ∈ T
  all_goals simp_all

theorem Local.support (h : Local T F a) {k : Exp α} (hk : coeff k F ≠ 0) :
    k.support ⊆ T := by_contra fun hn => hk ((h.coeffs k).trans (ite_eq_right hn))

theorem Local.mul (hF : Local T F a) (hG : Local U G b) (hd : Disjoint T U) :
    Local (T ∪ U) (F*G) (fun k => a k * b k) := by
  refine ⟨fun k => ?_, fun k l h => congrArg₂ (· * ·)
    (hF.eq k l fun i hi => h i (mem_union_left _ hi))
    (hG.eq k l fun i hi => h i (mem_union_right _ hi))⟩
  rw [coeff_mul, sum_eq_single_of_mem (k.filter (· ∈ T), k.filter (· ∉ T))
    (mem_antidiagonal.mpr (k.filter_add_filter_not (· ∈ T)))]
  · have ht : (k.filter (· ∈ T)).support ⊆ T :=
      fun i hi => (mem_filter.mp hi).2
    have hu : (k.filter (· ∉ T)).support ⊆ U ↔ k.support ⊆ T ∪ U := by
      simp only [Finsupp.support_filter, subset_iff, mem_filter, mem_union]
      grind only
    have ha := hF.eq (k.filter (· ∈ T)) k fun i hi => Finsupp.filter_apply_pos _ _ hi
    have hb := hG.eq (k.filter (· ∉ T)) k fun i hi =>
      Finsupp.filter_apply_pos _ _ (fun hit => Finset.disjoint_left.mp hd hit hi)
    simp only [hF.coeffs, hG.coeffs, ite_eq_left ht, hu, ha, hb, mul_ite, mul_zero]
  · refine fun ⟨x,y⟩ hxy h => by_contra fun hn => h ?_
    simpa only [mem_antidiagonal.mp hxy] using
      (split_unique hd (hF.support (left_ne_zero_of_mul hn))
        (hG.support (right_ne_zero_of_mul hn))).symm

theorem Local.one : Local (∅ : Finset α) (1 : QRing α) (fun _ => 1) := ⟨fun k => by simp [coeff_one], fun _ _ _ => rfl⟩

theorem Local.prod {s : Finset β} {r : β → Finset α} {f : β → QRing α}
    {A : β → Exp α → ℚ} (h : ∀ i ∈ s, Local (r i) (f i) (A i))
    (hd : (s:Set β).PairwiseDisjoint r) :
    Local (s.biUnion r) (∏ i ∈ s, f i) (fun k => ∏ i ∈ s, A i k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Local.one (α := α))
  | @insert i s hi ih =>
    have prev := ih (fun j hj => h j (mem_insert_of_mem hj))
      (fun _ hj _ hk => hd (mem_insert_of_mem hj) (mem_insert_of_mem hk))
    have dis : Disjoint (r i) (s.biUnion r) :=
      (disjoint_biUnion_right _ _ _).mpr fun j hj =>
        hd (mem_insert_self _ _) (mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    simpa only [biUnion_insert, prod_insert hi] using (h i (mem_insert_self _ _)).mul prev dis

def value (j : α) (T : Finset α) (e : ℕ → ℕ → ℚ) (k : Exp α) : ℚ :=
  multi T k * e (k j) (count T k)

omit [DecidableEq α] in
theorem multi_congr {k l : Exp α} (h : ∀ i ∈ T, k i = l i) : multi T k = multi T l :=
  congrArg Nat.cast (Nat.multinomial_congr h)

theorem value_congr {k l : Exp α} {j : α} {e : ℕ → ℕ → ℚ}
    (h : ∀ i ∈ insert j T, k i = l i) : value j T e k = value j T e l := by
  have he (i : α) (hi : i ∈ T) := h i (mem_insert_of_mem hi)
  rw [value, value, multi_congr he, h j (mem_insert_self _ _), count, count,
    sum_congr (rfl : T = T) he]

variable [Fintype α]

theorem Local.regular (T : Finset α) :
    Local T (sub T Harmonic.geom) (multi T) :=
  ⟨coeff_geom T, fun _ _ he => multi_congr he⟩

theorem Local.ordinary (c : Chart) {j : α} (hj : j ∉ T) :
    Local (insert j T) (rowF c j T) (value j T c.ordinary) :=
  ⟨coeff_rowF c hj, fun _ _ he => value_congr he⟩

theorem Local.inserted (c : Chart) {j : α} (hj : j ∉ T) :
    Local (insert j T) (rowF c j T * sub T (signedLog c.sign)) (value j T c.inserted) :=
  ⟨coeff_inserted c hj, fun _ _ he => value_congr he⟩

end MirrorPeriods.Variables

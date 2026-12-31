module

public import MirrorPeriods.IndexExtra.CoordinateRing

/-!
# Elementary extension over the deleted coordinate pairs
-/

@[expose] public section
namespace MirrorPeriods.Index

open Finset

variable {n : ℕ} {i j : Coord n} {s : Finset (Coord n)} {u : ConeRing n}
  {d m : ℕ}

theorem cancel_pair_left_power (hn : 2 ≤ n) (hij : i ≠ j)
    (h : variableClass i ^ d ∣ variableClass j * u) :
    variableClass i ^ d ∣ u := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    rw [pow_succ'] at h ⊢
    obtain ⟨v,rfl⟩ := cancel_pair hn hij (dvd_of_mul_right_dvd h)
    rw [mul_left_comm,(variable_regular hn i).dvd_cancel_left] at h
    exact (variable_regular hn i).dvd_cancel_left.mpr (ih h)

theorem cancel_pair_powers (hn : 2 ≤ n) (hij : i ≠ j)
    (h : variableClass i ^ d ∣ variableClass j ^ m * u) :
    variableClass i ^ d ∣ u := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (cancel_pair_left_power hn hij h)

theorem cancel_other_coords (hn : 2 ≤ n) (hi : i ∉ s)
    (h : variableClass i ^ d ∣ (∏ j ∈ s, variableClass j)^m * u) :
    variableClass i ^ d ∣ u := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert j s hj ih =>
    rw [prod_insert hj,mul_pow,mul_assoc] at h
    have hh := not_or.mp (mt mem_insert.mpr hi)
    exact ih hh.2 (cancel_pair_powers hn hh.1 h)

theorem divides_product_of_coordinates (hn : 2 ≤ n)
    (h : ∀ i ∈ s, variableClass i ^ d ∣ u) :
    (∏ i ∈ s, variableClass i)^d ∣ u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨v,hv⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    have ht := h i (mem_insert_self _ _)
    rw [hv] at ht
    obtain ⟨w,rfl⟩ := cancel_other_coords hn hi ht
    rw [prod_insert hi,mul_pow,hv]
    exact ⟨w,by ring⟩

/-- P is the product of all coordinates. D(P) is the open torus in the cone. -/
noncomputable def totalProduct (n : ℕ) : ConeRing n :=
  ∏ i : Coord n, variableClass i

/-- D(Pᵢ) allows the i-th coordinate, and only that coordinate, to vanish. -/
noncomputable def chartProduct (i : Coord n) : ConeRing n :=
  ∏ j ∈ univ.erase i, variableClass j

theorem total_regular (hn : 2 ≤ n) : IsLeftRegular (totalProduct n) :=
  IsLeftRegular.prod (fun i _ => variable_regular hn i)

theorem chart_mul (i : Coord n) :
    variableClass i * chartProduct i = totalProduct n :=
  mul_prod_erase _ _ (mem_univ i)

theorem chart_divisor (hn : 2 ≤ n)
    (h : ∀ i, ∃ m : ℕ, variableClass i ^ d ∣ chartProduct i ^ m * u) :
    totalProduct n ^ d ∣ u := by
  apply divides_product_of_coordinates hn
  intro i _
  obtain ⟨m,hm⟩ := h i
  exact cancel_other_coords hn (notMem_erase _ _) hm

/-- A fraction F/P^d is regular on every chart D(Pᵢ) if each restriction can
be written with just a power of Pᵢ in the denominator. -/
def ChartRegular (u : ConeRing n) (d : ℕ) :=
  ∀ i : Coord n, ∃ m : ℕ, ∃ a : ConeRing n, chartProduct i ^ m * u = totalProduct n ^ d * a

theorem hartogs (hn : 2 ≤ n) (h : ChartRegular u d) :
    ∃! a : ConeRing n, u = totalProduct n ^ d * a := by
  have hu : totalProduct n ^ d ∣ u := by
    apply chart_divisor hn
    intro i
    obtain ⟨m,a,ha⟩ := h i
    refine ⟨m,?_⟩
    rw [ha,← chart_mul i,mul_pow,mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨a,ha⟩ := hu
  exact ⟨a,ha,fun _ hh => (total_regular hn).pow _ (hh.symm.trans ha)⟩

/-- A section on the complement of pairwise intersections. Agreement on
D(P) is the ordinary localization relation, allowing an extra power of P. -/
structure ChartSection (n : ℕ) where
  pole : Coord n → ℕ
  num : Coord n → ConeRing n
  compatible : ∀ i j, ∃ k : ℕ,
    totalProduct n ^ k * (num i * chartProduct j ^ pole j) =
      totalProduct n ^ k * (num j * chartProduct i ^ pole i)

theorem ChartSection.extend (s : ChartSection n) (hn : 2 ≤ n) :
    ∃ a : ConeRing n, ∀ j, s.num j = chartProduct j ^ s.pole j * a := by
  let i : Coord n := .inr (firstSlot n)
  let u := variableClass i ^ s.pole i * s.num i
  have ht (j : Coord n) : chartProduct j ^ s.pole j * u =
      totalProduct n ^ s.pole i * s.num j := by
    obtain ⟨k,hk⟩ := s.compatible i j
    have he := (total_regular hn).pow _ hk
    unfold u
    rw [← chart_mul i,mul_pow]
    linear_combination variableClass i ^ s.pole i * he
  obtain ⟨a,ha,_⟩ := hartogs hn (show ChartRegular u (s.pole i) from
    fun j => ⟨s.pole j,s.num j,ht j⟩)
  refine ⟨a,?_⟩
  intro j
  apply (total_regular hn).pow (s.pole i)
  dsimp only
  rw [← ht j,ha,mul_left_comm]

end MirrorPeriods.Index

module

public import MirrorPeriods.IndexExtra.Regularity

/-!
# From local fractions to global regular functions
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Finset

variable {n : ℕ} {a : Cone n → ℂ}

/-- The ideal of polynomials clearing the denominators of a function on the open cone. -/
def multiplierIdeal (hn : 2 ≤ n) (a : Cone n → ℂ) : Ideal (ConePoly n) where
  carrier := {p | RegularCoefficient (fun x => a x * eval x.coord p)}
  zero_mem' := by
    simpa only [Set.mem_ofPred_eq,map_zero,mul_zero] using (regular_constant (n := n) 0)
  add_mem' := by
    intro p q hp hq
    change RegularCoefficient (fun x => a x * eval x.coord (p+q))
    simpa only [map_add,mul_add] using RegularCoefficient.add hp hq hn
  smul_mem' := by
    intro p q hq
    change RegularCoefficient (fun x => a x * eval x.coord (p*q))
    simpa only [map_mul,mul_left_comm (a _)] using (regular_eval p).mul hq hn

theorem equation_mem_multiplier (hn : 2 ≤ n) (a : Cone n → ℂ) :
    equationPoly n ∈ multiplierIdeal hn a := by
  change RegularCoefficient (fun x => a x * eval x.coord (equationPoly n))
  simpa only [eval_equation,Cone.equation,mul_zero] using (regular_constant (n := n) 0)

/-- Around each point, a function is represented by a polynomial quotient
on a principal open with nonvanishing denominator at the given point. -/
def LocallyRegular (a : Cone n → ℂ) : Prop :=
  ∀ x : Cone n, OffPairs x.coord → ∃ p q : ConePoly n, eval x.coord q ≠ 0 ∧
    ∀ y : Cone n, OffPairs y.coord → eval y.coord q ≠ 0 →
      a y * eval y.coord q = eval y.coord p

theorem LocallyRegular.multiplier (ha : LocallyRegular a) (hn : 2 ≤ n)
    (x : Cone n) (hx : OffPairs x.coord) :
    ∃ p ∈ multiplierIdeal hn a, eval x.coord p ≠ 0 := by
  obtain ⟨p,q,hq,h⟩ := ha x hx
  refine ⟨q*q,?_,?_⟩
  · change RegularCoefficient (fun y => a y * eval y.coord (q*q))
    apply (regular_eval (p*q)).congr
    intro y hy
    rw [map_mul,map_mul,← mul_assoc]
    by_cases hh : eval y.coord q = 0
    · rw [hh,mul_zero,mul_zero]
    rw [h y hy hh]
  rw [map_mul]; exact mul_ne_zero hq hq

noncomputable def chartPoly (i : Coord n) : ConePoly n :=
  ∏ j ∈ univ.erase i, X j

theorem chartPoly_class (i : Coord n) : polynomialClass n (chartPoly i) = chartProduct i := by
  rw [chartPoly,map_prod]; rfl

theorem LocallyRegular.chart_power (ha : LocallyRegular a) (hn : 2 ≤ n) (i : Coord n) :
    ∃ m : ℕ, chartPoly i ^ m ∈ multiplierIdeal hn a := by
  apply power_in_ideal
  intro x hx
  by_contra he
  have h (j : Coord n) (hj : j ≠ i) : x j ≠ 0 := by
    simp only [chartPoly,map_prod,eval_X,prod_ne_zero_iff,mem_erase,mem_univ,and_true] at he
    exact he j hj
  obtain ⟨j,hj,_⟩ := primitive_off i
  have hne : x ≠ 0 := fun hh => h j hj (congrFun hh j)
  have hv := hx _ (equation_mem_multiplier hn a)
  rw [eval_equation] at hv
  obtain ⟨p,hp,hpx⟩ := ha.multiplier hn ⟨x,hv,hne⟩ ⟨i,h⟩
  exact hpx (hx p hp)

theorem LocallyRegular.chart (ha : LocallyRegular a) (hn : 2 ≤ n) (i : Coord n) :
    ∃ m : ℕ, ∃ r : ConeRing n, ∀ x : Cone n, OffPairs x.coord →
      a x * coneEval x (chartProduct i)^m = coneEval x r := by
  obtain ⟨m,hm⟩ := ha.chart_power hn i
  change RegularCoefficient (fun x => a x * eval x.coord (chartPoly i ^ m)) at hm
  obtain ⟨r,hr,_⟩ := hm.global hn
  refine ⟨m,r,?_⟩
  intro x hx
  rw [← chartPoly_class,coneEval_poly,← map_pow,hr x hx]

theorem LocallyRegular.regular (ha : LocallyRegular a) (hn : 2 ≤ n) :
    RegularCoefficient a := by
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (ha.chart hn)
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice hm
  have he (i j : Coord n) :
      r i * chartProduct j ^ m j = r j * chartProduct i ^ m i := by
    apply open_ext hn
    intro x hx
    rw [map_mul,map_mul,← hr i x hx,← hr j x hx,map_pow,map_pow]
    ring
  let s : ChartSection n := ⟨m,r,fun i j => ⟨0,congrArg _ (he i j)⟩⟩
  obtain ⟨c,hc⟩ := s.extend hn
  apply regular_of_global c
  rintro x ⟨i,hi⟩
  apply mul_right_cancel₀ (pow_ne_zero (m i) ((coneEval_chart x i).mpr hi))
  have hci : r i = chartProduct i ^ m i * c := hc i
  rw [hr i x ⟨i,hi⟩,hci,map_mul,map_pow,mul_comm]

theorem RegularCoefficient.local (ha : RegularCoefficient a) (hn : 2 ≤ n) :
    LocallyRegular a := by
  obtain ⟨p,hp⟩ := regular_polynomial hn ha
  intro x _
  refine ⟨p,1,?_,?_⟩
  · rw [map_one]; exact one_ne_zero
  intro y hy _
  rw [map_one,mul_one,hp y hy]

theorem regular_local_iff (hn : 2 ≤ n) : RegularCoefficient a ↔ LocallyRegular a :=
  ⟨fun h => h.local hn,fun h => h.regular hn⟩

/-- Clearing any locally nonvanishing family of regular denominators suffices. -/
theorem regular_of_cover (hn : 2 ≤ n)
    (h : ∀ x : Cone n, OffPairs x.coord → ∃ b : Cone n → ℂ,
      RegularCoefficient b ∧ b x ≠ 0 ∧ RegularCoefficient (fun y => a y * b y)) :
    RegularCoefficient a := by
  apply (regular_local_iff hn).mpr
  intro x hx
  obtain ⟨b,hb,hbx,hab⟩ := h x hx
  obtain ⟨p,hp⟩ := regular_polynomial hn hab
  obtain ⟨q,hq⟩ := regular_polynomial hn hb
  refine ⟨p,q,?_,?_⟩
  · exact (hq x hx) ▸ hbx
  intro y hy _
  rw [← hq y hy,hp y hy]

end MirrorPeriods.Index

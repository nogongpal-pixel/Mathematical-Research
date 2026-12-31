module

public import MirrorPeriods.IndexExtra.OpenRegular

/-!
# Hartogs extension on each principal open
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Finset

variable {n : ℕ} {a b : Cone n → ℂ} {d p q : ConePoly n}

theorem FractionAt.multiplier (hn : 2 ≤ n) {x : Cone n}
    (ha : FractionAt (freeCone n) a x) :
    ∃ p ∈ multiplierIdeal hn a, eval x.coord p ≠ 0 := by
  obtain ⟨p,q,hq,h⟩ := ha
  refine ⟨q*q,?_,?_⟩
  · change RegularCoefficient (fun y => a y * eval y.coord (q*q))
    apply (regular_eval (p*q)).congr
    intro y hy
    rw [map_mul,map_mul,← mul_assoc]
    by_cases he : eval y.coord q = 0
    · rw [he,mul_zero,mul_zero]
    rw [h y hy he]
  rw [map_mul]; exact mul_ne_zero hq hq

theorem RegOn.chart_power (ha : RegOn (freeCone n ∩ principal d) a)
    (hn : 2 ≤ n) (i : Coord n) :
    ∃ m : ℕ, (d * chartPoly i)^m ∈ multiplierIdeal hn a := by
  apply power_in_ideal
  intro x hx
  by_contra he
  change eval x (d * chartPoly i) ≠ 0 at he
  rw [map_mul,mul_ne_zero_iff] at he
  have h (j : Coord n) (hj : j ≠ i) : x j ≠ 0 := by
    have hp := he.2
    simp only [chartPoly,map_prod,eval_X,prod_ne_zero_iff,mem_erase,mem_univ,and_true] at hp
    exact hp j hj
  obtain ⟨j,hj,_⟩ := primitive_off i
  have hne : x ≠ 0 := fun hh => h j hj (congrFun hh j)
  have hv := hx _ (equation_mem_multiplier hn a)
  rw [eval_equation] at hv
  let y : Cone n := ⟨x,hv,hne⟩
  have hq := fraction_of_principal (x := y) he.1 (ha y ⟨⟨i,h⟩,he.1⟩)
  obtain ⟨p,hp,hpx⟩ := hq.multiplier hn
  exact hpx (hx p hp)

theorem RegOn.common_power (ha : RegOn (freeCone n ∩ principal d) a) (hn : 2 ≤ n) :
    ∃ m : ℕ, ∀ i, (d * chartPoly i)^m ∈ multiplierIdeal hn a := by
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (ha.chart_power hn)
  refine ⟨univ.sup m,?_⟩
  intro i
  exact Ideal.mem_of_dvd _ (pow_dvd_pow _ (le_sup (mem_univ i))) (hm i)

theorem RegOn.clear_power (ha : RegOn (freeCone n ∩ principal d) a) (hn : 2 ≤ n) :
    ∃ m : ℕ, RegularCoefficient (fun x => a x * eval x.coord d ^ m) := by
  obtain ⟨m,hm⟩ := ha.common_power hn
  refine ⟨m,?_⟩
  apply regular_of_cover hn
  rintro x ⟨i,hi⟩
  refine ⟨_,regular_eval (chartPoly i ^ m),?_,?_⟩
  · rw [map_pow,← coneEval_poly,chartPoly_class]
    exact pow_ne_zero _ ((coneEval_chart x i).mpr hi)
  have hh : RegularCoefficient (fun y => a y * eval y.coord ((d * chartPoly i)^m)) := hm i
  apply hh.congr
  intro y _
  rw [map_pow,map_mul,mul_pow,map_pow,mul_assoc]

/-- A regular function on the intersection with a principal open has a
single numerator and a power of its defining polynomial as denominator. -/
theorem RegOn.principal_fraction (ha : RegOn (freeCone n ∩ principal d) a)
    (hn : 2 ≤ n) :
    ∃ p q : ConePoly n, (∀ x ∈ principal d, eval x.coord q ≠ 0) ∧
      ∀ x ∈ freeCone n, a x * eval x.coord q = eval x.coord p := by
  obtain ⟨m,hm⟩ := ha.clear_power hn
  obtain ⟨p,hp⟩ := regular_polynomial hn hm
  refine ⟨p,d^m,?_,?_⟩
  · intro x hx
    rw [map_pow]
    exact pow_ne_zero _ (mem_principal.mp hx)
  intro x hx
  rw [map_pow,hp _ hx]

theorem eval_ext (hn : 2 ≤ n)
    (h : ∀ x ∈ freeCone n, eval x.coord p = eval x.coord q) :
    ∀ x : Cone n, eval x.coord p = eval x.coord q := by
  have he : polynomialClass n p = polynomialClass n q := by
    apply open_ext hn
    intro x hx
    rw [coneEval_poly,coneEval_poly,h x hx]
  intro x
  rw [← coneEval_poly,← coneEval_poly,he]

/-- Identities of fractions on the free open continue across every deleted stratum. -/
theorem ratios_agree (hn : 2 ≤ n) {r t : ConePoly n}
    (hp : ∀ x ∈ freeCone n, a x * eval x.coord q = eval x.coord p)
    (hr : ∀ x ∈ freeCone n, a x * eval x.coord t = eval x.coord r) (y : Cone n) :
    eval y.coord p * eval y.coord t = eval y.coord r * eval y.coord q := by
  rw [← map_mul,← map_mul]
  apply eval_ext hn
  intro x hx
  rw [map_mul,map_mul,← hp x hx,← hr x hx]
  ring

variable {s : Set (Cone n)}

theorem ConeOpen.fractions (hs : ConeOpen s) (hn : 2 ≤ n)
    (ha : RegOn (freeCone n ∩ s) a) (x : Cone n) (hx : x ∈ s) :
    ∃ p q : ConePoly n, eval x.coord q ≠ 0 ∧
      ∀ y ∈ freeCone n, a y * eval y.coord q = eval y.coord p := by
  obtain ⟨d,hd,he⟩ := hs x hx
  obtain ⟨p,q,hq,h⟩ :=
    (ha.mono (Set.inter_subset_inter Set.Subset.rfl he)).principal_fraction hn
  exact ⟨p,q,hq x hd,h⟩

theorem ConeOpen.value (hs : ConeOpen s) (hn : 2 ≤ n)
    (ha : RegOn (freeCone n ∩ s) a) (x : Cone n) :
    ∃ c : ℂ, x ∈ s → ∀ p q : ConePoly n,
      (∀ y ∈ freeCone n, a y * eval y.coord q = eval y.coord p) →
      c * eval x.coord q = eval x.coord p := by
  by_cases hx : x ∈ s
  · obtain ⟨r,t,ht,hr⟩ := hs.fractions hn ha x hx
    refine ⟨eval x.coord r / eval x.coord t,?_⟩
    intro _ p q hp
    apply mul_right_cancel₀ ht
    rw [ratios_agree hn hp hr x,mul_right_comm,div_mul_cancel₀ _ ht]
  exact ⟨0,fun hx' => (hx hx').elim⟩

theorem ConeOpen.extend (hs : ConeOpen s) (hn : 2 ≤ n)
    (ha : RegOn (freeCone n ∩ s) a) :
    ∃ b : Cone n → ℂ, RegOn s b ∧ ∀ x ∈ freeCone n ∩ s, b x = a x := by
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (hs.value hn ha)
  refine ⟨b,?_,?_⟩
  · intro x hx
    obtain ⟨p,q,hq,h⟩ := hs.fractions hn ha x hx
    exact ⟨p,q,hq,fun y hy _ => hb y hy p q h⟩
  rintro x ⟨hu,hx⟩
  obtain ⟨p,q,hq,h⟩ := hs.fractions hn ha x hx
  exact mul_right_cancel₀ hq ((hb x hx p q h).trans (h x hu).symm)

theorem ConeOpen.unique (hs : ConeOpen s) (hn : 2 ≤ n)
    (ha : RegOn s a) (hb : RegOn s b)
    (h : ∀ x ∈ freeCone n ∩ s, a x = b x) : ∀ x ∈ s, a x = b x := by
  intro x hx
  obtain ⟨d,hd,hds⟩ := hs x hx
  obtain ⟨p,q,hq,hp⟩ := ha x hx
  obtain ⟨r,t,ht,hr⟩ := hb x hx
  let e := d*q*t
  have he : eval x.coord (p*t*e) = eval x.coord (r*q*e) := by
    apply eval_ext hn
    intro y hy
    simp only [map_mul]
    by_cases hey : eval y.coord e = 0
    · simp [hey]
    simp only [e,map_mul,mul_ne_zero_iff] at hey
    have hys := hds (mem_principal.mpr hey.1.1)
    rw [← hp y hys hey.1.2,← hr y hys hey.2,h y ⟨hy,hys⟩]
    ring
  have hex : eval x.coord e ≠ 0 := by
    simp only [e,map_mul,mul_ne_zero_iff]
    exact ⟨⟨hd,hq⟩,ht⟩
  simp only [map_mul,← hp x hx hq,← hr x hx ht] at he
  have h' := mul_right_cancel₀ hex he
  rw [mul_right_comm (b x)] at h'
  exact mul_right_cancel₀ hq (mul_right_cancel₀ ht h')

end MirrorPeriods.Index

module

public import MirrorPeriods.IndexExtra.NullTest

/-!
# Regular functions on the open cone as a subring
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Finset

variable {n : ℕ} {a b : Cone n → ℂ}

theorem regular_of_global (r : ConeRing n)
    (ha : ∀ x : Cone n, OffPairs x.coord → a x = coneEval x r) : RegularCoefficient a := by
  refine ⟨restrictCone r,?_⟩
  intro x i hi
  rw [ha x ⟨i,hi⟩]; exact (chartEval_class x i hi r).symm

theorem RegularCoefficient.global (ha : RegularCoefficient a) (hn : 2 ≤ n) :
    ∃! r : ConeRing n, ∀ x : Cone n, OffPairs x.coord → a x = coneEval x r := by
  obtain ⟨p,hp⟩ := regular_polynomial hn ha
  refine ⟨polynomialClass n p,?_,?_⟩
  · exact fun x hx => (hp x hx).trans (coneEval_poly x p).symm
  intro r hr
  exact open_ext hn fun x hx => (hr x hx).symm.trans ((hp x hx).trans (coneEval_poly x p).symm)

theorem RegularCoefficient.coord (i : Coord n) :
    RegularCoefficient (n := n) (fun x => x.coord i) :=
  regular_of_global (variableClass i) fun x _ => (coneEval_variable x i).symm

theorem RegularCoefficient.add (ha : RegularCoefficient a) (hb : RegularCoefficient b)
    (hn : 2 ≤ n) : RegularCoefficient (fun x => a x + b x) := by
  obtain ⟨r,hr,_⟩ := ha.global hn
  obtain ⟨s,hs,_⟩ := hb.global hn
  apply regular_of_global (r+s)
  intro x hx
  rw [hr x hx,hs x hx,map_add]

theorem RegularCoefficient.sub (ha : RegularCoefficient a) (hb : RegularCoefficient b)
    (hn : 2 ≤ n) : RegularCoefficient (fun x => a x - b x) := by
  obtain ⟨r,hr,_⟩ := ha.global hn
  obtain ⟨s,hs,_⟩ := hb.global hn
  apply regular_of_global (r-s)
  intro x hx
  rw [hr x hx,hs x hx,map_sub]

theorem RegularCoefficient.mul (ha : RegularCoefficient a) (hb : RegularCoefficient b)
    (hn : 2 ≤ n) : RegularCoefficient (fun x => a x * b x) := by
  obtain ⟨r,hr,_⟩ := ha.global hn
  obtain ⟨s,hs,_⟩ := hb.global hn
  apply regular_of_global (r*s)
  intro x hx
  rw [hr x hx,hs x hx,map_mul]

theorem RegularCoefficient.pow (ha : RegularCoefficient a) (hn : 2 ≤ n) (k : ℕ) :
    RegularCoefficient (fun x => a x ^ k) := by
  obtain ⟨r,hr,_⟩ := ha.global hn
  apply regular_of_global (r^k)
  intro x hx
  rw [hr x hx,map_pow]

variable {ι : Type*} {f : ι → Cone n → ℂ}

theorem regular_sum (hn : 2 ≤ n) (s : Finset ι) (hf : ∀ i, RegularCoefficient (f i)) :
    RegularCoefficient (fun x => ∑ i ∈ s, f i x) := by
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice fun i => ((hf i).global hn).exists
  apply regular_of_global (∑ i ∈ s, r i)
  intro x hx
  rw [map_sum]
  exact sum_congr rfl fun i _ => hr i x hx

theorem regular_prod (hn : 2 ≤ n) (s : Finset ι) (hf : ∀ i, RegularCoefficient (f i)) :
    RegularCoefficient (fun x => ∏ i ∈ s, f i x) := by
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice fun i => ((hf i).global hn).exists
  apply regular_of_global (∏ i ∈ s, r i)
  intro x hx
  rw [map_prod]
  exact prod_congr rfl fun i _ => hr i x hx

theorem RegularCoefficient.congr (ha : RegularCoefficient a)
    (h : ∀ x : Cone n, OffPairs x.coord → a x = b x) : RegularCoefficient b := by
  obtain ⟨s,hs⟩ := ha
  exact ⟨s,fun x i hi => (h x ⟨i,hi⟩).symm.trans (hs x i hi)⟩

theorem regular_eval (p : ConePoly n) :
    RegularCoefficient (fun x : Cone n => eval x.coord p) :=
  regular_of_global (polynomialClass n p) fun x _ => (coneEval_poly x p).symm

end MirrorPeriods.Index

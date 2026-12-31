module

public import MirrorPeriods.IndexExtra.OpenRegular

/-!
# Polynomial and nonvanishing tests on cone opens
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Finset

variable {n : ℕ} {s : Set (Cone n)} {a b : Cone n → ℂ}

theorem RegOn.pow (ha : RegOn s a) (m : ℕ) : RegOn s (fun x => a x ^ m) := by
  induction m with
  | zero =>
    simpa using reg_constant (n := n) s 1
  | succ m ih =>
    simpa only [pow_succ] using ih.mul ha

theorem RegOn.div (ha : RegOn s a) (hb : RegOn s b) (h : ∀ x ∈ s, b x ≠ 0) :
    RegOn s (fun x => a x / b x) := by
  intro x hx
  exact fraction_of_multiple hx hb ha (h x hx) fun y hy => div_mul_cancel₀ _ (h y hy)

theorem RegOn.sub (ha : RegOn s a) (hb : RegOn s b) :
    RegOn s (fun x => a x - b x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using ha.add ((reg_constant s (-1)).mul hb)

theorem reg_coord (s : Set (Cone n)) (i : Coord n) :
    RegOn s (fun x => x.coord i) := by
  simpa only [eval_X] using reg_polynomial s (X i)

theorem RegOn.eval (p : ConePoly n) {v : Cone n → Ambient n}
    (hv : ∀ i, RegOn s (fun x => v x i)) :
    RegOn s (fun x => MvPolynomial.eval (v x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C] using reg_constant s c
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    simpa only [map_mul,eval_X] using hp.mul (hv j)

variable {ι : Type*} {f : ι → Cone n → ℂ}

theorem reg_sum (t : Finset ι) (h : ∀ i, RegOn s (f i)) :
    RegOn s (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using reg_constant s 0
  | insert i t hi ih =>
    simpa only [sum_insert hi] using (h i).add ih

theorem reg_prod (t : Finset ι) (h : ∀ i, RegOn s (f i)) :
    RegOn s (fun x => ∏ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using reg_constant s 1
  | insert i t hi ih =>
    simpa only [prod_insert hi] using (h i).mul ih

theorem ConeOpen.nonzero (hs : ConeOpen s) (ha : RegOn s a) :
    ConeOpen (s ∩ {x | a x ≠ 0}) := by
  rintro x ⟨hx,hh⟩
  obtain ⟨d,hd,hds⟩ := hs x hx
  obtain ⟨p,q,hq,h⟩ := ha x hx
  refine ⟨d*p*q,?_,?_⟩
  · rw [map_mul,map_mul,← h x hx hq]
    exact mul_ne_zero (mul_ne_zero hd (mul_ne_zero hh hq)) hq
  intro y hy
  rw [mem_principal,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hy
  have hys := hds (mem_principal.mpr hy.1.1)
  exact ⟨hys,left_ne_zero_of_mul ((h y hys hy.2).symm ▸ hy.1.2)⟩

theorem coneOpen_iUnion {V : ι → Set (Cone n)} (hV : ∀ i, ConeOpen (V i)) :
    ConeOpen (⋃ i, V i) := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨d,hd,hs⟩ := hV i x hi
  exact ⟨d,hd,hs.trans (Set.subset_iUnion V i)⟩

theorem reg_of_local {V : ι → Set (Cone n)} (hV : ∀ i, ConeOpen (V i))
    (hs : s ⊆ ⋃ i, V i) (ha : ∀ i, RegOn (V i) a) : RegOn s a := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
  obtain ⟨d,hd,hs'⟩ := hV i x hi
  exact fraction_of_principal hd
    ((ha i).mono (Set.inter_subset_right.trans hs') x ⟨hx,hd⟩)

end MirrorPeriods.Index

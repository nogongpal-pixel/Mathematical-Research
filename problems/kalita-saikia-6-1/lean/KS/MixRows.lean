import KS.MixCoeff
import Mathlib.Tactic.Linarith

namespace KS
open Finset
namespace Mix

lemma sq2m (i : ℕ) : i^2%2=i%2 := by
  rw [pow_two, Nat.mul_mod]
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h <;> rw [h]

lemma odd_square (i : ℕ) (hi : i%2=1) : i^2%8=1 := by
  have h := sq2m i
  have h8 := mix_sq_mod8 i
  omega

lemma four_sq (i : ℕ) : (2*i)^2=4*i^2 := by ring

lemma sq_four (m : ℕ) : sq (4*m)=sq m := by
  have h : 0<4*m ∧ (4*m).sqrt^2=4*m ↔ 0<m ∧ m.sqrt^2=m := by
    constructor
    · rintro ⟨hm,hz⟩
      have he := sq2m (4*m).sqrt
      have hi : (4*m).sqrt = 2*((4*m).sqrt/2) := by omega
      rw [hi, four_sq] at hz
      have hs := Nat.eq_of_mul_eq_mul_left (by decide : 0<4) hz
      refine ⟨by omega, ?_⟩
      exact (congrArg (fun t : ℕ => t^2) (congrArg Nat.sqrt hs.symm)).trans
        (by rw [Nat.sqrt_eq'];exact hs)
    · rintro ⟨hm,hz⟩
      refine ⟨by omega, ?_⟩
      have hs : (2*m.sqrt)^2=4*m := by rw [four_sq,hz]
      rw [← hs,Nat.sqrt_eq']
  simp only [sq,h]

lemma sq_sum (n M : ℕ) (h : n ≤ M) :
    sq n = ∑ j ∈ range (M+1), if 0 < j ∧ j^2 = n then (1:ℤ) else 0 := by
  unfold sq
  split
  next hn =>
    have hm : n.sqrt ∈ range (M+1) := mem_range.mpr (by have := Nat.sqrt_le_self n; omega)
    have hp : 0 < n.sqrt := Nat.pos_of_ne_zero (mt Nat.sqrt_eq_zero.mp hn.1.ne')
    rw [sum_eq_single_of_mem _ hm, if_pos ⟨hp, hn.2⟩]
    exact fun i _ hi => if_neg fun hsq => hi (by rw [← hsq.2, Nat.sqrt_eq'])
  next hn =>
    symm
    refine sum_eq_zero fun i _ => if_neg ?_
    rintro ⟨hp, hz⟩
    exact hn ⟨hz ▸ pow_pos hp 2, by rw [← hz,Nat.sqrt_eq']⟩

def cell (h n i j : ℕ) : ℤ :=
  if 0<i ∧ 0<j ∧ i^2+h*j^2=n then 1 else 0

lemma le_sq (i : ℕ) : i ≤ i^2 := by nlinarith

lemma R_expand (h n M : ℕ) (hh : 0 < h) (hn : n ≤ M) :
    R h n = ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), cell h n i j := by
  have hs : range (n+1) ⊆ range (M+1) := range_mono (by omega)
  change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), cell h n i j) = _
  refine Eq.trans ?_ (sum_subset hs ?_)
  · refine sum_congr rfl fun i _ => sum_subset hs ?_
    intro j _ hj
    unfold cell
    apply if_neg
    have e : j ≤ h*j^2 := (le_sq j).trans (Nat.le_mul_of_pos_left _ hh)
    rw [mem_range] at hj
    omega
  · intro i _ hi
    refine sum_eq_zero fun j _ => ?_
    unfold cell
    apply if_neg
    rw [mem_range] at hi
    have := le_sq i
    omega

def row (h n i : ℕ) : ℤ :=
  if 0<i ∧ i^2≤n ∧ h ∣ n-i^2 then sq ((n-i^2)/h) else 0

lemma sum_cell (h n i M : ℕ) (hh : 0<h) (hn : n ≤ M) :
    (∑ j ∈ range (M+1), cell h n i j) = row h n i := by
  unfold row
  split
  next hi =>
    rw [sq_sum _ M ((Nat.div_le_self _ _).trans (by omega))]
    refine sum_congr rfl fun j _ => ?_
    have e : h*((n-i^2)/h)=n-i^2 := Nat.mul_div_cancel' hi.2.2
    have he : i^2+h*j^2=n ↔ j^2=(n-i^2)/h :=
      ⟨fun hz => Nat.eq_of_mul_eq_mul_left hh (by omega), fun hz => by rw [hz];omega⟩
    simp [cell,hi.1,he]
  next hi =>
    refine sum_eq_zero fun j _ => ?_
    unfold cell
    apply if_neg
    rintro ⟨hp,_,he⟩
    exact hi ⟨hp, by omega, ⟨j^2,by omega⟩⟩

lemma R_rows (h n M : ℕ) (hh : 0<h) (hn : n ≤ M) :
    R h n = ∑ i ∈ range (M+1), row h n i := by
  rw [R_expand h n M hh hn]
  exact sum_congr rfl fun i _ => sum_cell h n i M hh hn

end Mix
end KS

import KS.RepInv
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

namespace KS.Quad
open Finset

lemma parity {α : Type} (s : Finset α) (f : α → α) (P : α → Prop) [DecidablePred P]
    (hf : ∀ x ∈ s, f x ∈ s) (hi : ∀ x ∈ s, f (f x) = x)
    (hp : ∀ x ∈ s, f x = x ↔ P x) :
    2 ∣ ((s.card:ℤ) - (s.filter P).card) := by
  have h : ∑ _x ∈ s.filter (fun x => ¬ P x), (1 : ZMod 2) = 0 := by
    apply sum_involution (fun x _ => f x)
    · exact fun _ _ => by decide
    · exact fun x hx _ hfx => (mem_filter.mp hx).2 ((hp x (mem_filter.mp hx).1).mp hfx)
    · intro x hx
      obtain ⟨hx, hnx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hf x hx, ?_⟩
      intro h
      exact hnx ((hp x hx).mp (((hp _ (hf x hx)).mpr h).symm.trans (hi x hx)))
    · exact fun x hx => hi x (mem_filter.mp hx).1
  simp only [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h
  have h' := filter_card_add_filter_neg_card_eq_card (s:=s) P
  omega

def triples (h : ℤ) (m : ℕ) : Finset Tri :=
  let s := Icc (1:ℤ) (m:ℤ)
  (s ×ˢ s ×ˢ s).filter fun p => form h p = m

lemma mem_triples {h : ℤ} {m : ℕ} {p : Tri} (hh : 0 < h) :
    p ∈ triples h m ↔ Pos p ∧ form h p = m := by
  obtain ⟨x,y,z⟩ := p
  simp only [triples, mem_filter, mem_product, mem_Icc, Pos, form]
  constructor
  · omega
  · rintro ⟨⟨hx,hy,hz⟩,he⟩
    have h1 : 1 ≤ h*y := by have := mul_pos hh hy; omega
    have h2 : y ≤ h*y := by nlinarith
    have h3 : h*y ≤ h*y*z := by nlinarith
    have h4 : z ≤ h*y*z := by nlinarith
    have h5 : x ≤ x^2 := by nlinarith
    omega

end KS.Quad

import KS.RepSet
import KS.RepAux

namespace KS.Quad
open Finset

def pairs (m : ℕ) := m.divisorsAntidiagonal.filter fun p => p.1 < p.2

lemma pairs_tau {m : ℕ} (hm : Good m) :
    tau m = 2 * ((pairs m).card : ℤ) := by
  let P := fun p : ℕ × ℕ => p.1 < p.2
  have e : (m.divisorsAntidiagonal.filter (fun p => ¬P p)).card = (pairs m).card := by
    have sw (p : ℕ × ℕ) (h : p ∈ m.divisorsAntidiagonal) :
        p.swap ∈ m.divisorsAntidiagonal := by
      simpa using (Nat.mem_divisorsAntidiagonal.mpr
        (show p.swap.1 * p.swap.2 = m ∧ m ≠ 0 from
          ⟨(Nat.mul_comm p.2 p.1).trans (Nat.mem_divisorsAntidiagonal.mp h).1,
            (Nat.mem_divisorsAntidiagonal.mp h).2⟩))
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · rintro ⟨x,y⟩ h
      obtain ⟨hh,hn⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨sw _ hh, ?_⟩
      change ¬x<y at hn
      change y<x
      by_contra hn'
      have he : x^2=m := by
        rw [pow_two, show x=y by omega]
        simpa [show x=y by omega] using (Nat.mem_divisorsAntidiagonal.mp hh).1
      have he' : (x:ℤ)^2=m := by exact_mod_cast he
      have ha := sq8 (x:ℤ)
      unfold Good at hm
      omega
    · rintro ⟨x,y⟩ h
      obtain ⟨hh,hn⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨sw _ hh, not_lt.mpr (le_of_lt hn)⟩
  have ha := filter_card_add_filter_neg_card_eq_card (s:=m.divisorsAntidiagonal) P
  rw [e] at ha
  change (pairs m).card + (pairs m).card = _ at ha
  rw [← Nat.map_div_right_divisors, card_map] at ha
  unfold tau
  omega

lemma paired_congr {m : ℕ} {h d b : ℤ}
    (hh : (h=2 ∧ m%8=3) ∨ (h=4 ∧ m%8=5))
    (he : d*b=m) (hlt : d < b) :
    ∃ z : ℤ, 0<z ∧ b=d+h*z := by
  have hv : d*b%4 = (m:ℤ)%4 := by rw [he]
  rw [Int.mul_emod] at hv
  rcases hh with ⟨rfl,hm⟩|⟨rfl,hm⟩
  · use (b-d)/2
    rcases (show d%4=0 ∨ d%4=1 ∨ d%4=2 ∨ d%4=3 by omega) with u|u|u|u <;>
      rw [u] at hv <;> omega
  · use (b-d)/4
    rcases (show d%4=0 ∨ d%4=1 ∨ d%4=2 ∨ d%4=3 by omega) with u|u|u|u <;>
      rw [u] at hv <;> omega
end KS.Quad

module

public import MirrorPeriods.Triangles.Numeric

/-!
# The unique possible interior shape
-/

@[expose] public section
namespace MirrorPeriods.Triangles

open Multiset

variable {a k : ℕ}

/-- The dividing part is rounded up and the other part down. -/
def halves (m : ℕ) : Multiset ℕ := ((m+1)/2) ::ₘ {m/2}

theorem halves_sum (m : ℕ) : (halves m).sum = m := by
  simp [halves]
  omega

theorem halves_largest (m : ℕ) : largest (halves m) = (m+1)/2 := by
  rw [halves, largest_cons, largest_singleton]
  omega

theorem halves_energy (m : ℕ) :
    squares (halves m) + squares (halves (m+1)) = (m:ℤ) * ((m:ℤ)+1) + 1 := by
  simp only [halves, squares_cons, squares_singleton]
  have h₁ : (↑((m+1+1)/2) : ℤ) = (↑(m/2) : ℤ) + 1 := by omega
  have h₂ : (↑((m+1)/2) : ℤ) = (m:ℤ) - (↑(m/2) : ℤ) := by omega
  rw [h₁,h₂]
  rcases (show (m:ℤ) = 2*↑(m/2) ∨ (m:ℤ) = 2*↑(m/2)+1 by omega) with h | h <;> rw [h] <;> ring

def centralPartition (m : ℕ) (hm : 2 ≤ m) : m.Partition where
  parts := halves m
  parts_sum := halves_sum m
  parts_pos := by
    intro i hi
    simp [halves] at hi
    omega

theorem centralPair (ha : 3 ≤ a) :
    Admissible (centralPartition a (by omega)) (centralPartition (a+1) (by omega)) := by
  constructor
  · simpa only [centralPartition, Nat.cast_add, Nat.cast_one] using halves_energy a
  all_goals simp only [centralPartition, halves_largest]
  all_goals omega

theorem twoParts.eq_halves {p : a.Partition} (h : twoParts p)
    (hv : 2 * (largest p.parts:ℤ) - a ≤ 1) : p.parts = halves a := by
  have := twoParts.size p h
  refine h.trans ?_
  unfold halves
  rw [show a-largest p.parts = a/2 by omega, show largest p.parts = (a+1)/2 by omega]

theorem not_two_gap {p : a.Partition} (ha : 0 < a) (h : ¬twoParts p) :
    gap a (largest p.parts) (squares p.parts) := by
  exact split_gap _ ha h

theorem small_top_gap {p : a.Partition} (ha : 0 < a)
    (h : 2 * (largest p.parts:ℤ) - a < 0) :
    gap a (largest p.parts) (squares p.parts) := by
  apply not_two_gap ha
  intro he
  have := twoParts.size p he
  omega

variable {p : a.Partition} {q : (a+k).Partition}

theorem interior_data (hk : 1 ≤ k) (ha : (k+1)^2 < a) (h : Admissible p q)
    (hx : largest p.parts < a) (hy : largest q.parts < a) :
    Interior a k (largest p.parts) (largest q.parts) (squares p.parts) (squares q.parts) := by
  have hl : (k:ℤ)^2+2*k+2 ≤ a := by
    have he : ((k:ℤ)+1)^2 < a := by exact_mod_cast ha
    linarith
  have hj := h.joint
  rw [max_eq_right (Nat.le_add_right _ _)] at hj
  refine ⟨by omega,hl,by omega,by omega,by omega,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_add] using h.energy
  · exact cap_square p le_rfl
  · simpa only [Nat.cast_add] using cap_square q le_rfl
  · exact split_square p (by omega)
  simpa only [Nat.cast_add] using split_square q (by omega)

/-- Off the two faces, only consecutive sides admit a solution. -/
theorem middle (hk : 1 ≤ k) (ha : (k+1)^2 < a) (h : Admissible p q)
    (hx : largest p.parts < a) (hy : largest q.parts < a) :
    k = 1 ∧ p.parts = halves a ∧ q.parts = halves (a+k) := by
  have hd := interior_data hk ha h hx hy
  have h₁ := small_top_gap (p := p) (by omega)
  have h₂ := small_top_gap (p := q) (by omega)
  rw [Nat.cast_add] at h₂
  obtain ⟨hp,hq⟩ := hd.tight h₁ h₂
  rw [← Nat.cast_add] at hq
  have he : twoParts p := by_contra fun hh => hp (not_two_gap (by omega) hh)
  have hf : twoParts q := by_contra fun hh => hq (not_two_gap (by omega) hh)
  have hu := he.squares p
  have hv := hf.squares q
  rw [Nat.cast_add] at hv
  obtain ⟨h₃,h₄⟩ := hd.below h₁ h₂
  obtain ⟨hc,h₅,h₆⟩ := central hd.pos h₃ h₄ (by nlinarith only [hu,hv,hd.energy])
  exact ⟨by omega, he.eq_halves h₅, hf.eq_halves (by rwa [Nat.cast_add])⟩

end MirrorPeriods.Triangles

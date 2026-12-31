module

public import MirrorPeriods.TrianglesExtra.Ridges

/-!
# The six integral roof shapes
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

inductive Kind
  | A | B | C | D | E | F
  deriving DecidableEq

open Kind

instance : Fintype Kind where
  elems := {A,B,C,D,E,F}
  complete s := by cases s <;> simp

def Kind.sketch (s : Kind) (a i : ℕ) : ℤ :=
  match s with
  | A => if i = 0 then 0 else 1
  | B => min (i:ℤ) ((a:ℤ)+1-i)
  | C => if i = a then 1 else i
  | D => if i = 0 then 0 else (a:ℤ)+1-i
  | E => if i = 0 then 0 else if i = a then 1 else (i:ℤ)+1
  | F => min (2*(i:ℤ)) (2*((a:ℤ)-i)+1)

def Kind.grade (s : Kind) (a : ℕ) : ℕ :=
  match s with
  | A => 0
  | B => 1
  | C => a-2
  | D => 1
  | E => a-1
  | F => 2

def Kind.initial (s : Kind) (a : ℕ) : ℕ :=
  match s with
  | A | B | C => 1
  | D => a
  | E | F => 2

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
theorem Kind.sketch_start (s : Kind) (ha : 4 ≤ a) : s.sketch a 1 = s.initial a := by
  cases s <;> simp [sketch,initial,show 1 ≠ a by omega] <;> omega

theorem Kind.sketch_last (s : Kind) (ha : 4 ≤ a) : s.sketch a (a-1) = (s.grade a : ℤ) + 1 := by
  cases s <;> simp [sketch,grade,show a-1 ≠ 0 by omega,show a-1 ≠ a by omega] <;> omega

theorem Kind.identify {s t : Kind} (ha : 4 ≤ a) (h₁ : s.initial a = t.initial a)
    (h₂ : s.grade a = t.grade a) : s = t := by
  cases s <;> cases t <;> simp [initial,grade] at * <;> omega

theorem Ridge.low (h : Ridge a T) (ht : T 1 = 1) : ∃ s : Kind, ∀ i ≤ a, T i = s.sketch a i := by
  have ha := h.size
  have hp := h.pos (a-1) (by omega) (by omega)
  rcases lt_trichotomy (T (a-1)) 2 with hh|hh|hh
  · refine ⟨A,?_⟩
    intro i hi
    rw [sketch]
    split
    · next he => rw [he,h.zero]
    exact h.flat (by omega) (by omega) hi
  · exact ⟨B,fun _ hi => h.tent ht hh hi⟩
  refine ⟨C,?_⟩
  intro i hi
  rw [sketch]
  split
  · next he => rw [he,h.endpt]
  exact h.ramp ht (by omega) (by omega)

theorem Ridge.high (h : Ridge a T) (ht : 2 ≤ T 1) (hc : Hill a c T) :
    ∃ s : Kind, ∀ i ≤ a, T i = s.sketch a i := by
  have ha := h.size
  have hp := hc.peak
  have h₀ := h.zero
  have h₁ := h.endpt
  have hl : 0 < c := by by_contra! he; rw [show c = 0 by omega] at hp; omega
  have hw := hc.within
  have hu : c < a := by by_contra! he; rw [show c = a by omega] at hp; omega
  by_cases hL : c = 1
  · subst c
    refine ⟨D,?_⟩
    intro i hi
    rw [sketch]
    split
    · next he => rw [he,h₀]
    have := hc.down le_rfl (show 1 ≤ i by omega) hi
    have := hc.down (show 1 ≤ i by omega) hi le_rfl
    omega
  by_cases hR : c+1 = a
  · refine ⟨E,?_⟩
    intro i hi
    rw [sketch]
    split
    · next he => rw [he,h₀]
    split
    · next he => rw [he,h₁]
    have hh : i ≤ c := by omega
    have := hc.up (show 1 ≤ i by omega) hh
    have := hc.up hh le_rfl
    omega
  exact ⟨F,fun _ hi => hc.zigzag (by omega) (by omega) h₀ h₁ hi⟩

theorem Stair.classify (h : Stair a b w L R) (ha : 4 ≤ a) :
    ∃ s : Kind, ∀ i ≤ a, roof b w R i = s.sketch a i := by
  have ht := h.ridge ha
  have hp := ht.pos 1 le_rfl (by omega)
  by_cases he : roof b w R 1 = 1
  · exact ht.low he
  have hs : 2 ≤ roof b w R 1 := by omega
  obtain ⟨c,hc⟩ := ht.perm (h.every ha hs)
  exact ht.high hs hc

theorem Stair.endpoints {s : Kind} (h : Stair a b w L R) (ha : 4 ≤ a) (hc : largest R < a)
    (he : ∀ i ≤ a, roof b w R i = s.sketch a i) : R.card = s.initial a + w ∧ w = s.grade a := by
  have hx := he 1 (by omega)
  have hy := he (a-1) (by omega)
  rw [h.near,Kind.sketch_start s ha] at hx
  rw [h.far hc,Kind.sketch_last s ha] at hy
  omega

theorem Stair.by_card {s : Kind} (h : Stair a b w L R) (ha : 4 ≤ a) (hc : largest R < a)
    (he : R.card = s.initial a + w) (hg : w = s.grade a) :
    ∀ i ≤ a, roof b w R i = s.sketch a i := by
  obtain ⟨t,ht⟩ := h.classify ha
  obtain ⟨hk,hl⟩ := h.endpoints ha hc ht
  rwa [show s = t from Kind.identify ha (by omega) (by omega)]

end MirrorPeriods.Triangles.ZM

module

public import MirrorPeriods.Moments.Beta

/-!
# Any nonempty list closed under taking the complement 1-a
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

variable {s t : List ℝ} {a : ℝ}

structure Balanced (s : List ℝ) : Prop where
  mem : ∃ a, a ∈ s
  inside : ∀ a ∈ s, Inside a
  closed : ∀ a ∈ s, 1-a ∈ s

theorem perm_unit (h : s.Perm t) : unitMap s = unitMap t := by
  have hp : prodAt poch s = prodAt poch t := funext fun n =>
    (h.map (fun a => poch a n)).prod_eq
  have hh : sumAt harm s = sumAt harm t := funext fun n =>
    (h.map (fun a => harm a n)).sum_eq
  simp only [unitMap, logMap, hp, hh]

theorem Balanced.minimum (h : Balanced s) : ∃ a ∈ s, ∀ x ∈ s, a ≤ x := by
  obtain ⟨a, ha⟩ := h.mem
  simpa only [id_eq, List.mem_toFinset] using
    exists_min_image s.toFinset id ⟨a, List.mem_toFinset.mpr ha⟩

theorem Balanced.select (h : Balanced s) (ha : a ∈ s) (hl : ∀ x ∈ s, a ≤ x) :
    s.Perm [1/2] ∨ 1-a ∈ s.erase a := by
  by_cases he : 1-a = a
  case neg => exact .inr ((List.mem_erase_of_ne he).mpr (h.closed _ ha))
  by_cases hr : s.erase a = []
  · have hp := List.perm_cons_erase ha
    rw [hr, show a = 1/2 by linarith] at hp
    exact .inl hp
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hr
  have hx' := List.mem_of_mem_erase hx
  have hx'' : x = 1-a := by linarith [hl _ hx', hl _ (h.closed _ hx')]
  exact .inr (hx'' ▸ hx)

theorem Balanced.split (h : Balanced s) :
    s.Perm [1/2] ∨ ∃ (a : ℝ) (r : List ℝ), Good a r ∧ s.Perm (family r a) := by
  obtain ⟨a, ha, hl⟩ := h.minimum
  refine (h.select ha hl).imp_right fun hb => ?_
  refine ⟨a, (s.erase a).erase (1-a), ⟨h.inside _ ha, fun x hx => ?_⟩, ?_⟩
  · exact (fun he => ⟨h.inside x he, hl x he⟩) (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
  exact (List.perm_cons_erase ha).trans (((List.perm_cons_erase hb).cons a).trans
    (List.perm_append_comm (l₁ := [a,1-a]) (l₂ := (s.erase a).erase (1-a))))

theorem Balanced.positive (h : Balanced s) : Strict (unitMap s) := by
  rcases h.split with h' | ⟨a, r, ha, hp⟩
  · exact (perm_unit h').symm ▸ Half.positive
  exact (perm_unit hp).symm ▸ ha.positive

end MirrorPeriods.Moments

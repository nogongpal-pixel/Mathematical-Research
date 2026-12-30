module

public import MirrorPeriods.Moments.Symmetry
public import Mathlib.Data.Nat.Totient

/-!
# Krattenthaler–Rivoal tuples and the arithmetic scale
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Moments

def residuesOf (n : ℕ) : List ℝ :=
  ((Ico 1 n).filter fun r => r.Coprime n).toList.map fun r : ℕ => (r:ℝ)/n

def parameters (ns : List ℕ) := ns.flatMap residuesOf

def constN (n : ℕ) : ℝ :=
  (n:ℝ)^n.totient * ∏ p ∈ n.primeFactors, (p:ℝ)^(n.totient / (p-1))

def scaleN (ns : List ℕ) := (ns.map constN).prod

structure Admissible (ns : List ℕ) : Prop where
  nonempty : ns ≠ []
  valid : ∀ n ∈ ns, 2 ≤ n

variable {ns : List ℕ} {n : ℕ} {x : ℝ}

theorem mem_residues : x ∈ residuesOf n ↔
    ∃ r : ℕ, (1 ≤ r ∧ r < n) ∧ r.Coprime n ∧ (r:ℝ)/n = x := by
  simp only [residuesOf, List.mem_map, mem_toList, mem_filter, mem_Ico, and_assoc]

theorem Admissible.balanced (h : Admissible ns) : Balanced (parameters ns) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ h.nonempty
    exact ⟨_, List.mem_flatMap.mpr ⟨k, hk,
      mem_residues.mpr ⟨1, ⟨le_rfl, h.valid _ hk⟩, Nat.coprime_one_left _, rfl⟩⟩⟩
  · intro a ha
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ha
    obtain ⟨r, ⟨hr,hl⟩, _, rfl⟩ := mem_residues.mp hk
    have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
    exact ⟨div_pos (Nat.cast_pos.mpr hr) hp, (div_lt_one hp).mpr (Nat.cast_lt.mpr hl)⟩
  intro a ha
  obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨r, ⟨hr,hk'⟩, hcp, rfl⟩ := mem_residues.mp hm
  refine List.mem_flatMap.mpr ⟨k, hk, mem_residues.mpr ⟨k-r, by omega,
    (Nat.coprime_self_sub_left hk'.le).mpr hcp, ?_⟩⟩
  rw [Nat.cast_sub hk'.le, sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

theorem constN_pos (hn : 2 ≤ n) : 0 < constN n := by
  refine mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (prod_pos ?_)
  exact fun _ hp => pow_pos (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) _

theorem Admissible.scale_pos (h : Admissible ns) : 0 < scaleN ns := by
  apply List.prod_pos
  intro a ha
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  exact constN_pos (h.valid _ hm)

end MirrorPeriods.Moments

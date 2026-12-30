module

public import MirrorPeriods.Walk.Binary
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fintype.Card

/-!
# Two layers of lattice steps

Each bit selects a reflected or unreflected triangle. The digit alphabet
consists of the first unit vector, the second unit vector, and zero.
The bottom layer is the negative of the top layer.
-/

@[expose] public section
open Finset
namespace MirrorPeriods.Walk

abbrev Z := Fin 3 → ℤ
abbrev Choice (n : ℕ) := Digits n → Fin 3
abbrev Outcome (n : ℕ) := Bool × Choice n
variable {n : ℕ}

def dir (j : Fin 3) : Z := fun l => if j = l ∧ l ≠ 2 then 1 else 0

def pin : Z := ![0, 0, 1]

def top (b : Bits n) (c : Choice n) : Z :=
  pin + ∑ i, weight b i • dir (c i)

def step (b : Bits n) (p : Outcome n) : Z :=
  if p.1 then top b p.2 else -top b p.2

theorem top_apply (b : Bits n) (c : Choice n) (l : Fin 3) :
    top b c l = pin l + ∑ i, weight b i * dir (c i) l := by
  simp [top, Finset.sum_apply]

theorem top_height (b : Bits n) (c : Choice n) : top b c 2 = 1 := by simp [top_apply, pin, dir]

theorem top_injective (b : Bits n) : Function.Injective (top b) := by
  intro c d h
  have hh (u : Choice n) (l : Fin 3) (i : Digits n) :
      0 ≤ dir (u i) l ∧ dir (u i) l ≤ 1 := by grind [dir]
  have he (l : Fin 3) := binary_unique b (hh c l) (hh d l) (by
    simpa only [top_apply, add_right_inj] using congrFun h l)
  funext i
  have hc : dir (c i) = dir (d i) := funext fun l => congrFun (he l) i
  exact (show Function.Injective dir by decide) hc

theorem step_injective (b : Bits n) : Function.Injective (step b) := by
  rintro ⟨s, c⟩ ⟨t, d⟩ he
  have e := congrFun he 2
  cases s
  all_goals cases t
  all_goals simp_all [step, top_height, (top_injective b).eq_iff]

theorem outcome_card (n : ℕ) : Fintype.card (Outcome n) = 2 * 3^(n+2) := by
  simp [Outcome, Choice, Digits]

theorem neg_mem {b : Bits n} {v : Z} (h : v ∈ Set.range (step b)) :
    -v ∈ Set.range (step b) := by
  obtain ⟨⟨s, c⟩, rfl⟩ := h
  refine ⟨(!s, c), ?_⟩
  cases s
  all_goals simp [step]

theorem basic_mem (b : Bits n) (l : Fin 3) : pin - dir l ∈ Set.range (step b) := by
  refine ⟨(true, fun i => if i = 0 then l else 2), ?_⟩
  have hd : dir 2 = 0 := by decide
  simp [step, top, apply_ite dir, hd, smul_ite, weight_zero, sub_eq_add_neg]

theorem basis_expansion (x : Z) :
    x = (x 0 + x 1 + x 2) • (pin - dir 2) +
      (-x 0) • (pin - dir 0) + (-x 1) • (pin - dir 1) := by
  funext l
  fin_cases l
  all_goals norm_num [dir, pin]
  omega

theorem generates (b : Bits n) : AddSubgroup.closure (Set.range (step b)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hs (l : Fin 3) (k : ℤ) :=
    (AddSubgroup.closure _).zsmul_mem (AddSubgroup.subset_closure (basic_mem b l)) k
  rw [basis_expansion x]
  exact add_mem (add_mem (hs 2 _) (hs 0 _)) (hs 1 _)

end MirrorPeriods.Walk

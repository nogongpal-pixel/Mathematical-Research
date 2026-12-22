import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Rat

namespace A3

abbrev Word := List (Fin 9)

/-- A coefficient function of a single weight vanishes on all other lengths. -/
def supported (n : ℕ) (f : Word → ℚ) : Prop :=
  ∀ w : Word, w.length ≠ n → f w = 0

/-- Homogeneous piece of a subspace of coefficient functions. -/
def weightSpace (P : Submodule ℚ (Word → ℚ)) (n : ℕ) : Submodule ℚ (Word → ℚ) where
  carrier := {f | f ∈ P ∧ supported n f}
  zero_mem' := ⟨P.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun hf hg => ⟨P.add_mem hf.1 hg.1, fun w hw =>
    (congrArg₂ (· + ·) (hf.2 w hw) (hg.2 w hw)).trans (add_zero _)⟩
  smul_mem' := fun a _ hf => ⟨P.smul_mem a hf.1, fun w hw =>
    (congrArg (a • ·) (hf.2 w hw)).trans (smul_zero _)⟩

abbrev NormalWords (N : Word → Prop) (n : ℕ) :=
  {w : Word // w.length = n ∧ N w}

noncomputable def normalCount (N : Word → Prop) (n : ℕ) : ℕ :=
  Nat.card (NormalWords N n)

instance normalWords_finite (N : Word → Prop) (n : ℕ) : Finite (NormalWords N n) :=
  Finite.of_injective
    (fun w => Equiv.vectorEquivFin (Fin 9) n ⟨w.val, w.property.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun l : List.Vector (Fin 9) n => l.val)
       ((Equiv.vectorEquivFin (Fin 9) n).injective h)))

/-- Restriction to the prescribed normal words at a fixed weight. -/
def restrictNormal (P : Submodule ℚ (Word → ℚ)) (N : Word → Prop) (n : ℕ) :
    weightSpace P n →ₗ[ℚ] (NormalWords N n → ℚ) where
  toFun f w := f.val w.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictNormal_injective
    (P : Submodule ℚ (Word → ℚ)) (N : Word → Prop) (n : ℕ)
    (uniq : ∀ f ∈ P, (∀ w, N w → f w = 0) → f = 0) :
    Function.Injective (restrictNormal P N n) :=
  fun f g h => Subtype.ext (sub_eq_zero.mp (uniq (f.val - g.val)
    (P.sub_mem f.property.1 g.property.1) (fun w hw =>
      sub_eq_zero.mpr (if hn : w.length = n then congrFun h ⟨w, hn, hw⟩
                       else (f.property.2 w hn).trans (g.property.2 w hn).symm))))

open scoped Classical in
private theorem restrictNormal_surjective
    (P : Submodule ℚ (Word → ℚ)) (N : Word → Prop) (n : ℕ)
    (extn : ∀ g, supported n g → ∃ f ∈ P, (∀ w, N w → f w = g w) ∧ supported n f) :
    Function.Surjective (restrictNormal P N n) := fun g =>
  let G := fun w : Word => if h : w.length = n ∧ N w then g ⟨w, h⟩ else 0
  let hs : supported n G := fun _ hn => dif_neg (fun h => hn h.1)
  (extn G hs).elim (fun f hf => ⟨⟨f, hf.1, hf.2.2⟩, funext (fun w =>
    (hf.2.1 w.val w.property.2).trans (dif_pos w.property))⟩)

/-- Linear coordinates given by the normal words at this weight. -/
noncomputable def normalEquiv
    (P : Submodule ℚ (Word → ℚ)) (N : Word → Prop) (n : ℕ)
    (uniq : ∀ f ∈ P, (∀ w, N w → f w = 0) → f = 0)
    (extn : ∀ g, supported n g → ∃ f ∈ P, (∀ w, N w → f w = g w) ∧ supported n f) :
    weightSpace P n ≃ₗ[ℚ] (NormalWords N n → ℚ) :=
  LinearEquiv.ofBijective (restrictNormal P N n)
    ⟨restrictNormal_injective P N n uniq, restrictNormal_surjective P N n extn⟩

/-- Uniqueness and homogeneous extension give the exact dimension. -/
theorem finrank_weightSpace
    (P : Submodule ℚ (Word → ℚ)) (N : Word → Prop) (n : ℕ)
    (uniq : ∀ f ∈ P, (∀ w, N w → f w = 0) → f = 0)
    (extn : ∀ g, supported n g → ∃ f ∈ P, (∀ w, N w → f w = g w) ∧ supported n f) :
    Module.finrank ℚ (weightSpace P n) = normalCount N n :=
  letI := Fintype.ofFinite (NormalWords N n)
  (normalEquiv P N n uniq extn).finrank_eq.trans
    ((Module.finrank_pi ℚ).trans Nat.card_eq_fintype_card.symm)

/-- Continuations once the final three-letter block has begun. -/
noncomputable def tailX : Word → Prop
  | [] => True
  | a :: w => (a = 4 ∨ a = 5 ∨ a = 6) ∧ tailX w

/-- Continuations after the first zero of the four-letter block. -/
noncomputable def tailY : Word → Prop
  | [] => True
  | a :: w => ((a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) ∧ tailY w) ∨
    ((a = 5 ∨ a = 6) ∧ tailX w)

/-- Continuations after an initial two and before the first zero. -/
noncomputable def tailR : Word → Prop
  | [] => True
  | a :: w => ((a = 1 ∨ a = 2) ∧ tailR w) ∨ (a = 0 ∧ tailY w) ∨
    ((a = 5 ∨ a = 6) ∧ tailX w)

/-- Accepted normal words, allowing the empty word. -/
noncomputable def Normal : Word → Prop
  | [] => True
  | a :: w => (a = 2 ∧ tailR w) ∨ ((a = 5 ∨ a = 6) ∧ tailX w)

private def splitNormal (N : Word → Prop) (n : ℕ) :
    NormalWords N (n+1) ≃ (Σ i : Fin 9, NormalWords (fun w => N (i :: w)) n) where
  toFun
    | ⟨[], h⟩ => False.elim (Nat.succ_ne_zero n h.1.symm)
    | ⟨i :: w, h⟩ => ⟨i, w, Nat.succ.inj h.1, h.2⟩
  invFun
    | ⟨i, w, h⟩ => ⟨i :: w, congrArg Nat.succ h.1, h.2⟩
  left_inv
    | ⟨[], h⟩ => False.elim (Nat.succ_ne_zero n h.1.symm)
    | ⟨_ :: _, _⟩ => rfl
  right_inv
    | ⟨_, _, _⟩ => rfl

theorem normalCount_succ (N : Word → Prop) (n : ℕ) :
    normalCount N (n+1) = ∑ i : Fin 9, normalCount (fun w => N (i :: w)) n :=
  (Nat.card_congr (splitNormal N n)).trans Nat.card_sigma

theorem normalCount_zero (N : Word → Prop) (h : N []) : normalCount N 0 = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b => Subtype.ext ((List.length_eq_zero_iff.mp a.property.1).trans
        (List.length_eq_zero_iff.mp b.property.1).symm)⟩, ⟨⟨[], rfl, h⟩⟩⟩

@[simp] theorem normalCount_false (n : ℕ) : normalCount (fun _ => False) n = 0 :=
  Nat.card_eq_zero.mpr (.inl ⟨fun w => w.property.2⟩)

private theorem tailX_step (n : ℕ) : normalCount tailX (n + 1) = 3 * normalCount tailX n := by
  simp (config := { decide := true }) [normalCount_succ, Fin.sum_univ_succ, tailX]
  ring

private theorem tailY_step (n : ℕ) : normalCount tailY (n + 1) =
    4 * normalCount tailY n + 2 * normalCount tailX n := by
  simp (config := { decide := true }) [normalCount_succ, Fin.sum_univ_succ, tailY]
  ring

private theorem tailR_step (n : ℕ) : normalCount tailR (n + 1) =
    2 * normalCount tailR n + normalCount tailY n + 2 * normalCount tailX n := by
  simp (config := { decide := true }) [normalCount_succ, Fin.sum_univ_succ, tailR]
  ring

private theorem Normal_step (n : ℕ) : normalCount Normal (n + 1) =
    normalCount tailR n + 2 * normalCount tailX n := by
  simp (config := { decide := true }) [normalCount_succ, Fin.sum_univ_succ, Normal]
  ring

private theorem tailX_count (n : ℕ) : normalCount tailX n = 3^n :=
  Nat.rec (normalCount_zero tailX trivial) (fun k ih => (tailX_step k).trans
    ((congrArg (3 * ·) ih).trans ((Nat.mul_comm ..).trans (pow_succ 3 k).symm))) n

private theorem tailY_count (n : ℕ) : normalCount tailY n + 2 * 3^n = 3 * 4^n :=
  Nat.rec (by simp [normalCount_zero tailY trivial]) (fun k ih => by
    rw [tailY_step, tailX_count, pow_succ, pow_succ]
    omega) n

private theorem tailR_count (n : ℕ) : 2 * normalCount tailR n + 2^n = 3 * 4^n :=
  Nat.rec (by simp [normalCount_zero tailR trivial]) (fun k ih => by
    rw [tailR_step, tailX_count, pow_succ, pow_succ]
    have hy := tailY_count k
    omega) n

/-- The number of accepted words at all positive weights, with denominators cleared. -/
theorem count_Normal (n : ℕ) :
    2 * normalCount Normal (n+1) + 2^n = 3 * 4^n + 4 * 3^n := by
  rw [Normal_step, tailX_count]
  have hr := tailR_count n
  omega

/-- Any homogeneous system admitting free and unique normal coordinates has
the He--Li--Yang dimension at every positive weight. -/
theorem finrank_of_normal
    (P : Submodule ℚ (Word → ℚ)) (n : ℕ)
    (uniq : ∀ f ∈ P, (∀ w, Normal w → f w = 0) → f = 0)
    (extn : ∀ g, supported (n+1) g → ∃ f ∈ P,
      (∀ w, Normal w → f w = g w) ∧ supported (n+1) f) :
    2 * Module.finrank ℚ (weightSpace P (n+1)) + 2^n = 3 * 4^n + 4 * 3^n := by
  rw [finrank_weightSpace P Normal (n+1) uniq extn, count_Normal]
end A3

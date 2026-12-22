import A3.Linear
import A3.Dimension
import Mathlib.Tactic.Abel

namespace A3

abbrev SeqQ := Word → ℚ
abbrev Arr := Word → SeqQ

def Adj (f : SeqQ) : Prop := ∀ u v : Word, Pairs (fun i j => f (u ++ i :: j :: v))
def First (f : SeqQ) : Prop :=
  ∀ i : Letter, i ≠ 2 → i ≠ 5 → i ≠ 6 → ∀ v : Word, f (i::v) = 0
def Admissible (f : SeqQ) : Prop := Adj f ∧ First f

theorem pairs_zero : Pairs (fun _ _ => 0) :=
  fun i j _ => (sub_zero _).trans (act_zero i j).symm

theorem pairs_add {x y : Mat} (hx : Pairs x) (hy : Pairs y) :
    Pairs (fun i j => x i j + y i j) :=
  fun i j h => by rw [act_add, ← hx i j h, ← hy i j h]; ring

theorem pairs_smul (c : ℚ) {x : Mat} (hx : Pairs x) :
    Pairs (fun i j => c * x i j) :=
  fun i j h => by rw [act_smul, ← hx i j h, mul_sub]

def space : Submodule ℚ SeqQ where
  carrier := { f | Admissible f }
  zero_mem' := ⟨fun _ _ => pairs_zero, fun _ _ _ _ _ => rfl⟩
  add_mem' := fun {f g} hf hg => ⟨fun u v => pairs_add (hf.1 u v) (hg.1 u v),
    fun i a b c v => by simp only [Pi.add_apply, hf.2 i a b c v, hg.2 i a b c v, add_zero]⟩
  smul_mem' := fun c {f} hf => ⟨fun u v => pairs_smul c (hf.1 u v), fun i a b d v =>
    by simp only [Pi.smul_apply, hf.2 i a b d v, smul_zero]⟩

theorem homogeneous {f : SeqQ} (hf : Admissible f) (n : ℕ) :
    Admissible (fun w => if w.length = n then f w else 0) := by
  refine ⟨fun u v => ?_, fun i a b c v => by simp [hf.2 i a b c v]⟩
  by_cases h : u.length + (v.length + 1 + 1) = n
  · simpa only [List.length_append, List.length_cons, h, if_true] using hf.1 u v
  · simpa only [List.length_append, List.length_cons, h, if_false] using pairs_zero

end A3

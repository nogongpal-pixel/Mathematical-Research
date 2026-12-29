import BlockDefs
import Permutations
import Represent

/-!
# Enumeration of toroidal permutations and finite words

`toroidal n` lists without repetitions the permutations on 0,...,n-1
for which each diagonal map x ↦ f(x) ± x is injective modulo n.
Function equality for finite domains is decidable by pointwise comparison.
-/
namespace QueensBlocks
open QueensPerm

variable {α β : Type} {n : Nat}

def functionDecEq [DecidableEq α] (n : Nat) : DecidableEq (Fin n → α) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) ⟨funext, fun h i => congrFun h i⟩

private def addLetter (a : α) (f : Fin n → α) : Fin (n+1) → α :=
  Fin.cases (motive := fun _ => α) a f

def words (alphabet : List α) : (n : Nat) → List (Fin n → α)
  | 0 => [fun i => Fin.elim0 i]
  | m+1 => alphabet.flatMap fun a => (words alphabet m).map (addLetter a)

theorem words_length (alphabet : List α) (n : Nat) :
    (words alphabet n).length = alphabet.length ^ n := by
  induction n with
  | zero => simp [words]
  | succ m ih =>
    rw [words, Nat.pow_succ]
    exact flat_length _ (fun a _ => by rw [List.length_map, ih])

theorem words_nd {alphabet : List α} (nd : alphabet.Nodup) (n : Nat) :
    (words alphabet n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ m ih =>
    rw [words]
    refine List.pairwise_flatMap.mpr ⟨fun a _ => List.pairwise_map.mpr (ih.imp ?_), nd.imp ?_⟩
    · intro f g ne e
      apply ne
      funext i
      exact congrFun e i.succ
    · intro a b ne f hf g hg e
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hf
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hg
      exact ne (congrFun e 0)

theorem words_mem {alphabet : List α} (all : ∀ a, a ∈ alphabet) (f : Fin n → α) :
    f ∈ words alphabet n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun x => Fin.elim0 x)
  | succ m ih =>
    rw [words]
    refine List.mem_flatMap.mpr ⟨f 0,all _,List.mem_map.mpr
      ⟨fun i => f i.succ, ih _, ?_⟩⟩
    funext x
    exact Fin.cases (motive := fun x =>
      addLetter (f 0) (fun i : Fin m => f i.succ) x = f x) rfl (fun _ => rfl) x

theorem all_fin (i : Fin n) : i ∈ List.finRange n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem nd_fin (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt e
  have eq := congrArg Fin.val e
  simp [List.getElem_finRange] at eq
  omega

def plus (f : Micro n) (x : Fin n) : Int := (f x).val + (x.val : Int)

def minus (f : Micro n) (x : Fin n) : Int :=
  ((f x).val : Int) - x.val + n

abbrev ResidueInj (v : Fin n → Int) : Prop :=
  ∀ x y, v x % (n:Int) = v y % (n:Int) → x = y

abbrev Toroidal (f : Micro n) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ ResidueInj (plus f) ∧ ResidueInj (minus f)

def toroidal (n : Nat) : List (Micro n) :=
  (words (List.finRange n) n).filter (fun f => decide (Toroidal f))

theorem toroidal_nd (n : Nat) : (toroidal n).Nodup :=
  (words_nd (nd_fin n) n).filter _

theorem mem_toroidal {f : Micro n} : f ∈ toroidal n ↔ Toroidal f := by
  rw [toroidal,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right (words_mem all_fin f)

/-- Unshifted diagonal formulas, for the standard toroidal counting theorem. -/
theorem standard_toroidal (f : Micro n) :
    f ∈ toroidal n ↔
    (∀ x y, f x = f y → x = y) ∧
    (∀ x y, ((f x).val + (x.val : Int)) % (n:Int) =
        ((f y).val + (y.val : Int)) % (n:Int) → x = y) ∧
    (∀ x y, ((f x).val - (x.val : Int)) % (n:Int) =
        ((f y).val - (y.val : Int)) % (n:Int) → x = y) := by
  simp only [mem_toroidal, Toroidal, ResidueInj, plus, minus, Int.add_emod_self]

end QueensBlocks

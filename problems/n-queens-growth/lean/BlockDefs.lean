import Std

/-!
A block choice is a permutation of 0,...,n-1. Within one profile all
columns have the same ordinary diagonal representative at a given residue.
-/

namespace QueensBlocks

abbrev Micro (n : Nat) := Fin n → Fin n

structure Profile (n : Nat) (H : List (Micro n)) : Prop where
  nd : H.Nodup
  inj : ∀ f ∈ H, ∀ x y, f x = f y → x = y
  sum : ∀ f ∈ H, ∀ x y, (f x).val + x.val = (f y).val + y.val → x = y
  diff : ∀ f ∈ H, ∀ x y, ((f x).val : Int) - x.val = ((f y).val : Int) - y.val → x = y
  sum_eq : ∀ f ∈ H, ∀ g ∈ H, ∀ x y : Fin n, ∀ m : Int,
    ((f x).val : Int) + x.val = ((g y).val : Int) + y.val + m * (n : Int) →
    ((f x).val : Int) + x.val = ((g y).val : Int) + y.val
  diff_eq : ∀ f ∈ H, ∀ g ∈ H, ∀ x y : Fin n, ∀ m : Int,
    ((f x).val : Int) - x.val = ((g y).val : Int) - y.val + m * (n : Int) →
    ((f x).val : Int) - x.val = ((g y).val : Int) - y.val

end QueensBlocks

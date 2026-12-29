import Std

/-! Products and sums on lists of natural numbers for finite counting. -/

namespace QueensAMGM

def prod : List Nat → Nat
  | [] => 1
  | x::xs => x * prod xs

@[simp] theorem prod_nil : prod [] = 1 := rfl
@[simp] theorem prod_cons (x : Nat) (xs : List Nat) : prod (x::xs) = x * prod xs := rfl

theorem prod_append (xs ys : List Nat) :
    prod (xs ++ ys) = prod xs * prod ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_assoc]

theorem sum_append (xs ys : List Nat) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem prod_perm {xs ys : List Nat} (perm : xs.Perm ys) :
    prod xs = prod ys := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sum_perm {xs ys : List Nat} (perm : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem prod_scale (xs : List Nat) (n : Nat) :
    prod (xs.map (· * n)) = prod xs * n^xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, prod_cons, ih, prod_cons, List.length_cons, Nat.pow_succ]
    ac_rfl

theorem sum_scale (xs : List Nat) (n : Nat) :
    (xs.map (· * n)).sum = xs.sum * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul]

end QueensAMGM

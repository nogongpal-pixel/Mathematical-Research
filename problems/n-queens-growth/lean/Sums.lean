import Entropy

namespace QueensChain
open QueensAMGM
variable {α β : Type}

def total (xs : List α) (f : α → Nat) := (xs.map f).sum
def mult (xs : List α) (f : α → Nat) := prod (xs.map f)
@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl
@[simp] theorem total_cons (a : α) (xs : List α) (f : α → Nat) :
    total (a::xs) f = f a + total xs f := rfl
@[simp] theorem mult_nil (f : α → Nat) : mult [] f = 1 := rfl
@[simp] theorem mult_cons (a : α) (xs : List α) (f : α → Nat) :
    mult (a::xs) f = f a * mult xs f := rfl
theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [total_cons, ih]; omega
theorem total_mul (xs : List α) (f : α → Nat) (b : Nat) :
    total xs (fun x => f x * b) = total xs f * b := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_mul]
theorem total_const (xs : List α) (b : Nat) :
    total xs (fun _ => b) = xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
theorem total_le {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem a hx))
theorem term_le {xs : List α} {a : α} (h : a ∈ xs) (f : α → Nat) : f a ≤ total xs f := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rcases List.mem_cons.mp h with rfl|h'
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h') (Nat.le_add_left _ _)
theorem interchange (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons, ih, total_add]
theorem mult_congr {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    mult xs f = mult xs g := congrArg prod (List.map_congr_left h)
theorem mult_mul (xs : List α) (f g : α → Nat) :
    mult xs (fun x => f x * g x) = mult xs f * mult xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [mult_cons, ih]; ac_rfl
theorem mult_const (xs : List α) (b : Nat) :
    mult xs (fun _ => b) = b^xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih, Nat.pow_succ, Nat.mul_comm]
theorem mult_pos {xs : List α} {f : α → Nat} (h : ∀ x ∈ xs, 0 < f x) : 0 < mult xs f := by
  apply QueensGrowth.prod_pos
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact h a ha

def indicator [DecidableEq α] (a b : α) := if a = b then 1 else 0
theorem unique_hit [DecidableEq α] {xs : List α} {a : α} (nd : xs.Nodup) (h : a ∈ xs) :
    total xs (fun b => indicator b a) = 1 := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    obtain ⟨nmem, nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl | h'
    · have z : total xs (fun b => indicator b a) ≤ total xs (fun _ => 0) := by
        apply total_le
        intro c hc
        simp [indicator, show c ≠ a from fun e => nmem (e ▸ hc)]
      rw [total_const, Nat.mul_zero] at z
      rw [total_cons, Nat.eq_zero_of_le_zero z]
      simp [indicator]
    · have ne : b ≠ a := fun e => nmem (e.symm ▸ h')
      rw [total_cons, ih nd' h']
      simp [indicator, ne]

end QueensChain

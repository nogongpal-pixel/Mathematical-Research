/-
Model ID: GPT-6 (exact ID unavailable)
The pivot argument in RankOne.md §1. Shift lower bounds to zero.
Rows are pivot valuations and columns are central valuations.
-/
namespace BKN.Pivot

structure Difference (R : Type) where
  zero : R
  sub : R → R → R
  cancel : ∀ {x y}, sub x y = zero → x = y

abbrev Rows (R : Type) := Nat → Nat → R
namespace Difference
variable {R : Type} (s : Difference R)

/-- Translate by a nonnegative power of the pivot variable. -/
def prev (z : R) : Nat → Nat → (Nat → R) → R
  | 0, i, g => g i
  | _+1, 0, _ => z
  | r+1, i+1, g => prev z r i g

/-- Coefficients after multiplication by 1 - U^r Z. -/
def step (r : Nat) (f : Rows R) (i : Nat) : Nat → R
  | 0 => f i 0
  | n+1 => s.sub (f i (n+1)) (prev s.zero r i fun j => f j n)

/-- Store each strictly positive exponent r as r-1. -/
def positive : List Nat → Rows R → Rows R
  | [], f => f
  | r::rs, f => s.step (r+1) (positive rs f)

def differences : Nat → Rows R → Rows R
  | 0, f => f
  | m+1, f => s.step 0 (differences m f)

def finiteRows (f : Rows R) := ∀ i, ∃ N, ∀ n, N ≤ n → f i n = s.zero

private theorem zeroPrev (z : R) (g : Nat → R) :
    ∀ r i, (∀ j, j ≤ i → g j = z) → prev z r i g = z
  | 0, i, h => h i (Nat.le_refl _)
  | _+1, 0, _ => rfl
  | r+1, i+1, h => zeroPrev z g r i (fun j hj => h j (Nat.le.step hj))

private theorem zeroEarlier (z : R) (g : Nat → R) (r : Nat) :
    ∀ i, (∀ j, j < i → g j = z) → prev z (r+1) i g = z
  | 0, _ => rfl
  | i+1, h => zeroPrev z g r i (fun j hj => h j (Nat.succ_le_succ hj))

private theorem next (r : Nat) (f : Rows R) (i N M : Nat)
    (e : ∀ j, j < i → ∀ n, N ≤ n → f j n = s.zero)
    (p : ∀ n, M ≤ n → s.step (r+1) f i n = s.zero) :
    ∀ n, N + M + 1 ≤ n → f i n = s.zero
  | 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | n+1, h =>
    let hn := Nat.le_trans (Nat.le_add_right N M) (Nat.le_of_succ_le_succ h)
    let hm := Nat.le_trans (Nat.le.step (Nat.le_add_left M N)) h
    let eq : f i (n+1) = prev s.zero (r+1) i (fun j => f j n) := s.cancel (p (n+1) hm)
    eq.trans (zeroEarlier s.zero _ r i (fun j hj => e j hj n hn))

theorem strip (r : Nat) (f : Rows R) (p : s.finiteRows (s.step (r+1) f)) :
    ∀ i : Nat, ∃ N, ∀ j, j < i → ∀ n, N ≤ n → f j n = s.zero
  | 0 => ⟨0, fun j hj => False.elim (Nat.not_succ_le_zero j hj)⟩
  | i+1 =>
    let ⟨N,e⟩ := strip r f p i
    let ⟨M,b⟩ := p i
    ⟨N+M+1, fun j hj n hn =>
      (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hj)).elim
        (fun lt => e j lt n (Nat.le_trans (Nat.le.step (Nat.le_add_right N M)) hn))
        (fun eq => eq.symm ▸ s.next r f i N M e b n hn)⟩

theorem remove (r : Nat) (f : Rows R) (p : s.finiteRows (s.step (r+1) f)) :
    s.finiteRows f :=
  fun i =>
    let ⟨N,e⟩ := s.strip r f p (i+1)
    ⟨N,e i (Nat.le_refl _)⟩

/-- After removing all positive-slope Euler factors, only the zero-slope
multiplicity remains in the recurrence at each fixed pivot valuation. -/
theorem pivot (rs : List Nat) (m : Nat) (f : Rows R)
    (p : s.finiteRows (s.positive rs (s.differences m f))) :
    s.finiteRows (s.differences m f) :=
  List.rec (motive := fun xs => s.finiteRows (s.positive xs (s.differences m f)) →
      s.finiteRows (s.differences m f))
    (fun h => h) (fun r xs ih h => ih (s.remove r (s.positive xs _) h)) rs p

end Difference
end BKN.Pivot
#print axioms BKN.Pivot.Difference.pivot

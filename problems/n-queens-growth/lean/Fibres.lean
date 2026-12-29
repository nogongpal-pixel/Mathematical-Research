import Sums

/-! Group histories by common initial segment. D is a common denominator.
Each distinct next letter contributes at most its weight once per history,
even when many continuations use that letter. -/
namespace QueensChain
open QueensGrowth
variable {α : Type} [DecidableEq α] [Inhabited α]
variable {paths : List (List α)} {i : Nat}

def count (paths : List (List α)) (i : Nat) (s : List α) :=
  total paths (fun y => indicator (y.take i) s)

def fibre (paths : List (List α)) (i : Nat) (x : List α) :=
  count paths i (x.take i)

def nextAt (i : Nat) (x : List α) := x[i]?.getD default

def share (paths : List (List α)) (i D : Nat) (q : α → Nat) (x : List α) :=
  q (nextAt i x) * (D / fibre paths (i+1) x)

omit [Inhabited α] in
theorem fibre_pos (paths : List (List α)) (i : Nat) (x : List α) (hx : x ∈ paths) :
    0 < fibre paths i x := by
  have h := term_le hx (fun y => indicator (y.take i) (x.take i))
  exact Nat.lt_of_lt_of_le (by simp [indicator]) h

omit [DecidableEq α] in
theorem next_app {x : List α} (h : i < x.length) :
    x.take (i+1) = x.take i ++ [nextAt i x] := by
  simp only [nextAt, List.getElem?_eq_getElem h, List.take_succ_eq_append_getElem h,
    Option.getD_some]

theorem one_letter (len : ∀ x ∈ paths, i < x.length) (D : Nat) (q : α → Nat)
    (s : List α) (e : α) :
    total paths (fun x => indicator (x.take (i+1)) (s ++ [e]) * share paths i D q x) ≤
    q e * D := by
  let n := count paths (i+1) (s ++ [e])
  calc
    _ ≤ total paths (fun x => indicator (x.take (i+1)) (s ++ [e]) * (q e * (D / n))) := by
      apply total_le
      intro x hx
      by_cases he : x.take (i+1) = s ++ [e]
      · have he' := congrArg List.getLast? he
        rw [next_app (len x hx)] at he'
        have he'' : nextAt i x = e := by simpa using he'
        simp only [share, he'', fibre, he, n, Nat.le_refl]
      · simp [indicator,he]
    _ = n * (q e * (D/n)) := total_mul _ _ _
    _ = q e * (D/n*n) := by ac_rfl
    _ ≤ q e * D := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem one_history (len : ∀ x ∈ paths, i < x.length) (D : Nat) (q : α → Nat)
    (choices : List α → List α)
    (ok : ∀ x ∈ paths, nextAt i x ∈ choices (x.take i)) (y : List α) :
    total paths (fun x => indicator (y.take i) (x.take i) * share paths i D q x) ≤
    total (choices (y.take i)) q * D := by
  let f := fun (x : List α) (e : α) =>
    indicator (x.take (i+1)) (y.take i ++ [e]) * share paths i D q x
  calc
    _ ≤ total paths (fun x => total (choices (y.take i)) (f x)) := by
      apply total_le
      intro x hx
      by_cases he : y.take i = x.take i
      · have h := term_le (show nextAt i x ∈ choices (y.take i) from he.symm ▸ ok x hx) (f x)
        refine Nat.le_trans ?_ h
        simp [f, indicator, he, next_app (len x hx)]
      · simp [indicator, he]
    _ = total (choices (y.take i)) (fun e => total paths (fun x => f x e)) :=
      interchange _ _ f
    _ ≤ total (choices (y.take i)) (fun e => q e * D) :=
      total_le (fun e _ => one_letter len D q (y.take i) e)
    _ = _ := total_mul _ _ _

def norm (paths : List (List α)) (i : Nat) (q : α → Nat)
    (choices : List α → List α) :=
  total paths (fun y => total (choices (y.take i)) q)

theorem transport (len : ∀ x ∈ paths, i < x.length) (D : Nat) (q : α → Nat)
    (choices : List α → List α)
    (ok : ∀ x ∈ paths, nextAt i x ∈ choices (x.take i)) :
    total paths (fun x => fibre paths i x * share paths i D q x) ≤
    norm paths i q choices * D := by
  let f := fun x y : List α => indicator (y.take i) (x.take i) * share paths i D q x
  calc
    _ = total paths (fun x => total paths (f x)) := by
      simp only [f,total_mul,fibre,count]
    _ = total paths (fun y => total paths (fun x => f x y)) := interchange _ _ f
    _ ≤ total paths (fun y => total (choices (y.take i)) q * D) :=
      total_le fun y _ => one_history len D q choices ok y
    _ = _ := total_mul _ _ _

end QueensChain

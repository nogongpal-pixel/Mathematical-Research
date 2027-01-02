/-
Model ID: GPT-6 (exact ID unavailable)
One orbit of eigenvalues modulo q^Z. Translate all positions so that the
first position is positive. A Frobenius string has indices a,...,a+n.
Its kernel contributes once at a. The first excluded index is a+n+1.
-/
namespace BKN.Strings

structure Chain where
  a : Nat
  n : Nat

def hit (x k : Nat) : Nat := if x = k then 1 else 0

private theorem yes (x : Nat) : hit x x = 1 :=
  match (inferInstance : Decidable (x = x)) with
  | .isTrue h => by unfold hit; exact if_pos h
  | .isFalse h => False.elim (h rfl)

private theorem no {x y : Nat} (h : x ≠ y) : hit x y = 0 := if_neg h

private theorem step (x y : Nat) : hit (x+1) (y+1) = hit x y :=
  match Nat.decEq x y with
  | .isTrue h => h ▸ (yes (x+1)).trans (yes x).symm
  | .isFalse h => (no (fun e => h (Nat.succ.inj e))).trans (no h).symm

def row (a k : Nat) : Nat → Nat
  | 0 => hit a k
  | n+1 => row a k n + hit (a+(n+1)) k

def start (k : Nat) (c : Chain) := hit c.a k
def stop (k : Nat) (c : Chain) := hit (c.a+c.n+1) k
def mass (k : Nat) (c : Chain) := row c.a k c.n
def total (f : Chain → Nat) : List Chain → Nat
  | [] => 0
  | c::l => f c + total f l

private theorem one (a k : Nat) : ∀ n,
    row a (k+1) n + hit (a+n+1) (k+1) = hit a (k+1) + row a k n
  | 0 => congrArg (hit a (k+1) + ·) (step a k)
  | n+1 =>
    (congrArg (· + hit (a+(n+1)+1) (k+1)) (one a k n)).trans
      ((congrArg (hit a (k+1) + row a k n + ·) (step (a+(n+1)) k)).trans
        (Nat.add_assoc _ _ _))

/-- Order of the gamma factor, written without subtraction. -/
theorem order (k : Nat) : ∀ l,
    total (mass (k+1)) l + total (stop (k+1)) l =
    total (start (k+1)) l + total (mass k) l
  | [] => rfl
  | c::l =>
    (Nat.add_add_add_comm (mass (k+1) c) (total (mass (k+1)) l)
      (stop (k+1) c) (total (stop (k+1)) l)).trans
      ((congrArg (· + (total (mass (k+1)) l + total (stop (k+1)) l))
        (one c.a k c.n)).trans
          ((congrArg (start (k+1) c + mass k c + ·) (order k l)).trans
            (Nat.add_add_add_comm _ _ _ _)))

private theorem away (l : List Chain) (f : Chain → Nat)
    (h : ∀ c, c ∈ l → f c = 0) : total f l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    exact (congrArg (· + total f l) (h c (.head _))).trans
      ((Nat.zero_add _).trans (ih (fun d x => h d (.tail _ x))))

private theorem cancel (a b : Nat) : ∀ k, a+k ≤ b+k → a ≤ b
  | 0, h => h
  | k+1, h => cancel a b k (Nat.le_of_succ_le_succ h)

private theorem append (f : Chain → Nat) (l r : List Chain) :
    total f (l ++ r) = total f l + total f r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons c l ih =>
    exact (congrArg (f c + ·) ih).trans (Nat.add_assoc _ _ _).symm

/-- The face strings have the smallest center B/2 in this orbit.
The other centers need not agree. The ambient strings can be grouped
differently, provided their semisimple multiplicities agree. -/
theorem multiplicity (B : Nat) (face other ambient : List Chain)
    (low : ∀ c, c ∈ face → c.a + (c.a+c.n) = B)
    (rest : ∀ c, c ∈ other → B ≤ c.a + (c.a+c.n))
    (same : ∀ i, total (mass i) (face ++ other) = total (mass i) ambient)
    (k : Nat) : total (start (k+1)) face ≤ total (start (k+1)) ambient := by
  let i := k+1
  match Nat.lt_or_ge B (i+i) with
  | .inl gt =>
    have zero : total (start i) face = 0 :=
      away face _ (fun c hc => no (fun e =>
        let bound := Nat.add_le_add (Nat.le_refl c.a) (Nat.le_add_right c.a c.n)
        Nat.not_le_of_lt gt (Nat.le_trans
          (Nat.le_of_eq (congrArg (fun x => x+x) e.symm))
          (Nat.le_trans bound (Nat.le_of_eq (low c hc))))))
    exact Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)
  | .inr le =>
    have clear (l : List Chain) (h : ∀ c, c ∈ l → B ≤ c.a + (c.a+c.n)) :
        total (stop i) l = 0 := by
      apply away
      intro c hc
      apply no
      intro e
      have lt : c.a + (c.a+c.n) < i+i :=
        Nat.lt_of_le_of_lt
          (Nat.add_le_add (Nat.le_trans (Nat.le_add_right c.a c.n)
            (Nat.le_of_lt (Nat.lt_succ_self (c.a+c.n)))) (Nat.le_refl _))
          (Nat.add_lt_add_left (Nat.lt_succ_self _) _)
          |> fun t => Nat.lt_of_lt_of_le t (Nat.le_of_eq (congrArg (fun x => x+x) e))
      exact Nat.not_le_of_lt lt (Nat.le_trans le (h c hc))
    have z : total (stop i) (face ++ other) = 0 :=
      (append _ face other).trans
        ((congrArg (· + total (stop i) other)
          (clear face (fun c h => Nat.le_of_eq (low c h).symm))).trans
            ((Nat.zero_add _).trans (clear other rest)))
    have bound : total (start i) (face ++ other) + total (mass k) ambient ≤
        total (start i) ambient + total (mass k) ambient :=
      calc
        _ = total (start i) (face ++ other) + total (mass k) (face ++ other) :=
          congrArg (_ + ·) (same k).symm
        _ = _ := (order k (face ++ other)).symm
        _ = total (mass i) (face ++ other) + 0 := congrArg (_ + ·) z
        _ = total (mass i) ambient := same i
        _ ≤ total (mass i) ambient + total (stop i) ambient := Nat.le_add_right _ _
        _ = _ := order k ambient
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq
      (append (start i) face other).symm)) (cancel _ _ _ bound)

end BKN.Strings
#print axioms BKN.Strings.order
#print axioms BKN.Strings.multiplicity

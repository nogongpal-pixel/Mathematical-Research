import GreedyMarginal

/-!
# Finite stopped walks with integer transition scores

The rule is evaluated on the choices already made. A node with no
moves is a leaf. A nonempty node has a finite list of distinct moves
with strictly positive scores. At depth zero the walk stops regardless
of the rule. Paths are stored in chronological order.
-/
namespace QueensWalk
open QueensChain

structure Rule (α : Type) where
  moves : List α → List α
  score : List α → α → Nat
  nd : ∀ p, (moves p).Nodup
  positive : ∀ p, ∀ e ∈ moves p, 0 < score p e

structure Law (α : Type) where
  paths : List (List α)
  weight : List α → Nat

variable {α : Type}

/-- Continue the same rule after the first choice e. -/
def Rule.after (r : Rule α) (e : α) : Rule α where
  moves p := r.moves (e :: p)
  score p := r.score (e :: p)
  nd p := r.nd (e :: p)
  positive p := r.positive (e :: p)

def Law.mass (L : Law α) : Nat := total L.paths L.weight

def leaf : Law α where
  paths := [[]]
  weight
    | [] => 1
    | _ :: _ => 0

/-- A common multiple of all child masses. -/
def common (r : Rule α) (C : α → Law α) := mult (r.moves []) (fun e => (C e).mass)

/-- Multiply all weights inside one subtree by the same factor. -/
def factor (r : Rule α) (C : α → Law α) (e : α) :=
  common r C / (C e).mass * r.score [] e

def branch (r : Rule α) (C : α → Law α) : Law α where
  paths := (r.moves []).flatMap fun e => (C e).paths.map (List.cons e)
  weight
    | [] => 0
    | e :: p => (C e).weight p * factor r C e

variable [DecidableEq α]

def run : Nat → Rule α → Law α
  | 0, _ => leaf
  | K+1, r => if r.moves [] = [] then leaf
    else branch r (fun e => run K (r.after e))

structure Spec (K : Nat) (r : Rule α) (L : Law α) : Prop where
  nd : L.paths.Nodup
  pos : ∀ p ∈ L.paths, 0 < L.weight p
  mass : 0 < total L.paths L.weight
  len : ∀ p ∈ L.paths, p.length ≤ K
  step : ∀ p ∈ L.paths, ∀ i e, p[i]? = some e → e ∈ r.moves (p.take i)
  stop : ∀ p ∈ L.paths, p.length < K → r.moves p = []
  ratio : ∀ p ∈ L.paths, ∀ i e, p[i]? = some e →
    total (r.moves (p.take i)) (r.score (p.take i)) *
      prefixMass L.paths L.weight (i+1) p =
    r.score (p.take i) e * prefixMass L.paths L.weight i p

theorem Spec.inverse {K : Nat} {r : Rule α} {L : Law α}
    (h : Spec K r L) {a b : Nat → α → Nat}
    (bound : ∀ p ∈ L.paths, ∀ i < K, ∀ e, p[i]? = some e →
      a i e * r.score (p.take i) e ≤
      b i e * total (r.moves (p.take i)) (r.score (p.take i))) :
    InverseBound L.paths L.weight K a b := by
  intro i hi p hp e he
  have pos := Nat.lt_of_lt_of_le (r.positive _ _ (h.step p hp i e he))
    (term_le (h.step p hp i e he) (r.score (p.take i)))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm, h.ratio p hp i e he, ← Nat.mul_assoc,
      Nat.mul_left_comm _ (b i e), ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (bound p hp i hi e he)

end QueensWalk

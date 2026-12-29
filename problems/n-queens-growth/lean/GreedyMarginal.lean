import WeightedChain
import Product

/-! A lower bound on inverse conditional probabilities depending only on
the step and the chosen edge can be charged to the unconditional marginal
of that edge. A null symbol needs no bound and contributes a factor one.
All marginal numerators and observed transition ratios are exact. -/

namespace QueensChain
open QueensUpper QueensMass

variable {α : Type}

theorem mult_mono {xs : List α} {a b : α → Nat}
    (h : ∀ x ∈ xs, a x ≤ b x) : mult xs a ≤ mult xs b := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp h
    exact Nat.mul_le_mul hx (ih hs)

variable [DecidableEq α] {ps : List (List α)} {S : List α} {K : Nat}
  {w : List α → Nat} {a b : Nat → α → Nat}

def eventMass (ps : List (List α)) (w : List α → Nat) (i : Nat) (e : α) :=
  total ps (fun p => indicator p[i]? (some e) * w p)

def eventProduct (ps : List (List α)) (w : List α → Nat) (K : Nat)
    (S : List α) (a : Nat → α → Nat) :=
  mult (List.range K) (fun i => mult S (fun e => a i e ^ eventMass ps w i e))

theorem event_factor (nd : S.Nodup) (sup : ∀ p ∈ ps, ∀ e ∈ p, e ∈ S)
    (w : List α → Nat) (i : Nat) (a : α → Nat) :
    mult S (fun e => a e ^ eventMass ps w i e) =
    mult ps (fun p => (p[i]?.map a).getD 1 ^ w p) := by
  induction ps with
  | nil => simp [eventMass, mult_const]
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := List.forall_mem_cons.mp sup
    have here : mult S (fun e => a e ^ indicator p[i]? (some e)) = (p[i]?.map a).getD 1 := by
      cases h : p[i]? with
      | none => simp [indicator,mult_const]
      | some x =>
        have hx : x ∈ p := by
          obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
          exact e ▸ List.getElem_mem hi
        simpa [indicator] using letter_power S nd a (hp x hx)
    unfold eventMass at *
    simp only [total_cons, Nat.pow_add, Nat.pow_mul, mult_mul, mult_cons]
    rw [power_product,here,ih hs]

theorem prefix_submass (ps : List (List α)) (w : List α → Nat)
    (i : Nat) (p : List α) : prefixMass ps w (i+1) p ≤ prefixMass ps w i p := by
  rw [prefix_step,prefixMass]
  apply total_le
  intro q _
  split
  · rename_i h
    exact Nat.le_of_eq (if_pos h.1).symm
  exact Nat.zero_le _

/-- At each observed real edge the inverse conditional probability
is at least a(i,e)/b(i,e), expressed by cross multiplication. -/
def InverseBound (ps : List (List α)) (w : List α → Nat) (K : Nat)
    (a b : Nat → α → Nat) : Prop :=
  ∀ i < K, ∀ p ∈ ps, ∀ e, p[i]? = some e →
    a i e * prefixMass ps w (i+1) p ≤ b i e * prefixMass ps w i p

theorem marginal_chain (nd : S.Nodup) (sup : ∀ p ∈ ps, ∀ e ∈ p, e ∈ S)
    (inv : InverseBound ps w K a b) :
    eventProduct ps w K S a * chainDenom ps w K ≤
      eventProduct ps w K S b * chainNumer ps w K := by
  unfold eventProduct chainDenom chainNumer
  rw [← mult_mul,← mult_mul]
  apply mult_mono
  intro i hi
  rw [event_factor nd sup, event_factor nd sup,stage,stage,← mult_mul,← mult_mul]
  apply mult_mono
  intro p hp
  rw [← Nat.mul_pow,← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  cases h : p[i]? with
  | none => simpa using prefix_submass ps w i p
  | some e => exact inv i (List.mem_range.mp hi) p hp e h

theorem marginal_transfer {x y d : Nat}
    (nd : S.Nodup) (sup : ∀ p ∈ ps, ∀ e ∈ p, e ∈ S)
    (pos : ∀ i < K, ∀ e ∈ S, 0 < b i e) (inv : InverseBound ps w K a b)
    (est : x ^ total ps w * eventProduct ps w K S b ^ d ≤
      y ^ total ps w * eventProduct ps w K S a ^ d) :
    x ^ total ps w * chainDenom ps w K ^ d ≤
      y ^ total ps w * chainNumer ps w K ^ d := by
  have hp : 0 < eventProduct ps w K S b := mult_pos fun i hi =>
    mult_pos fun e he => Nat.pow_pos (pos i (List.mem_range.mp hi) e he)
  apply Nat.le_of_mul_le_mul_right (c := eventProduct ps w K S b ^ d) _ (Nat.pow_pos hp)
  rw [Nat.mul_right_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ est) ?_
  rw [Nat.mul_assoc,← Nat.mul_pow,Nat.mul_right_comm _ (chainNumer ps w K ^ d),
    Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (marginal_chain nd sup inv) _)

#print axioms marginal_transfer
end QueensChain

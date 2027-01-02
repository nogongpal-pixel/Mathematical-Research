/-
Model ID: GPT-6 (exact ID unavailable)
Backwards extension at fixed compact open level. The observable f ranges
over all central transforms. A branch applies z_j and moves by j > 0.
The two laws on combine are pointwise, avoiding function extensionality.
-/
namespace BKN.Recurrence

variable {I F V : Type}

structure Scheme (I F V : Type) where
  shift : I → Nat
  positive : ∀ i, 1 ≤ shift i
  act : I → F → F
  combine : (I → V) → V
  congr : ∀ u v, (∀ i, u i = v i) → combine u = combine v
  zero : V
  vanishes : ∀ u, (∀ i, u i = zero) → combine u = zero

namespace Scheme
variable (s : Scheme I F V)

def step (A : F → Nat → V) (f : F) (n : Nat) : V :=
  s.combine (fun i => A (s.act i f) (n+s.shift i))

def iter (a : F → Nat → V) : Nat → F → Nat → V
  | 0 => a
  | k+1 => s.step (iter a k)

def extendsAt (N : Nat) (a A : F → Nat → V) : Prop :=
  (∀ f n, N ≤ n → A f n = a f n) ∧ (∀ f n, A f n = s.step A f n)

def tailLaw (N : Nat) (a : F → Nat → V) : Prop :=
  ∀ f n, N ≤ n → a f n = s.step a f n

def extension (N : Nat) (a : F → Nat → V) := s.iter a N

private theorem advance (n k : Nat) (i : I) :
    n + (k+1) ≤ n + s.shift i + k :=
  Nat.le_trans (Nat.le_of_eq (Nat.add_right_comm n k 1))
    (Nat.add_le_add_right (Nat.add_le_add_left (s.positive i) n) k)

variable {N : Nat} {a A : F → Nat → V}

theorem tail (h : s.tailLaw N a) :
    ∀ k f n, N ≤ n → s.iter a k f n = a f n
  | 0, _, _, _ => rfl
  | k+1, f, n, hn =>
    (s.congr _ _ (fun i => tail h k (s.act i f) (n + s.shift i)
       (Nat.le_trans hn (Nat.le_add_right n _)))).trans (h f n hn).symm

theorem stable (h : s.tailLaw N a) :
    ∀ k f n, N ≤ n+k → s.iter a k f n = s.iter a (k+1) f n
  | 0, f, n, hn => h f n hn
  | k+1, f, n, hn =>
    s.congr _ _ (fun i => stable h k (s.act i f) (n+s.shift i)
      (Nat.le_trans hn (s.advance n k i)))

theorem existence (h : s.tailLaw N a) : s.extendsAt N a (s.extension N a) :=
  ⟨s.tail h N, fun f n => s.stable h N f n (Nat.le_add_left _ _)⟩

private theorem agrees (h : s.extendsAt N a A) :
    ∀ k f n, N ≤ n+k → A f n = s.iter a k f n
  | 0, f, n, hn => h.1 f n hn
  | k+1, f, n, hn =>
    (h.2 f n).trans (s.congr _ _ (fun i =>
      agrees h k (s.act i f) (n+s.shift i) (Nat.le_trans hn (s.advance n k i))))

theorem unique (h : s.extendsAt N a A) (f : F) (n : Nat) :
    A f n = s.extension N a f n :=
  s.agrees h N f n (Nat.le_add_left _ _)

/-- Outside is the joint invariant that the initial Cartan exponent
exceeds the proposed bound and f has support bounded by the translated
bound. The input stay is the one-step Cartan estimate, with unchanged
level and threshold. -/
theorem support (h : s.extendsAt N a A) (Outside : F → Nat → Prop)
    (stay : ∀ f n, Outside f n → ∀ i, Outside (s.act i f) (n+s.shift i))
    (vanish : ∀ f n, N ≤ n → Outside f n → a f n = s.zero) :
    ∀ f n, Outside f n → A f n = s.zero := by
  have go : ∀ k f n, N ≤ n+k → Outside f n → A f n = s.zero := by
    intro k
    induction k with
    | zero => exact fun f n hn u => (h.1 f n hn).trans (vanish f n hn u)
    | succ k ih =>
      exact fun f n hn u => (h.2 f n).trans (s.vanishes _ (fun i =>
        ih _ _ (Nat.le_trans hn (s.advance n k i)) (stay f n u i)))
  exact fun f n => go N f n (Nat.le_add_left _ _)

end Scheme
end BKN.Recurrence

#print axioms BKN.Recurrence.Scheme.existence
#print axioms BKN.Recurrence.Scheme.unique
#print axioms BKN.Recurrence.Scheme.support

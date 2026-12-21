import Init

namespace QProof.Tail

def n₀ (m : Nat) := max 100 m

/-- Twice the splitting parameter. -/
def l₂ (m : Nat) := if m ≤ 12 then 11 else 6

def H (m : Nat) := 40 * l₂ m

/-- The extra denominator of T_w. -/
def k (w : Nat) := max (w - 3) 1

/-- Numerator of T_w with denominator 8 * H^w * k(w). -/
def T (m n w : Nat) : Nat :=
  match w with
  | 0 => 8 * (7 * n^3)
  | 1 => 8 * H m * (8 * n^2)
  | 2 => 8 * (H m)^2 * (13 * n)
  | 3 => 8 * (H m)^3 * (2 * n)
  | _ => (l₂ m)^3 * 168^w + (8 * 16384) * (5 * l₂ m)^w

structure State where
  b₀ : Nat
  b₁ : Nat
  b₂ : Nat
  choose : Nat
  num : Nat
  den : Nat

def init : State := ⟨1,1,2,1,0,1⟩

def step (m n s : Nat) (a : State) : State :=
  let w := m - s
  let b := a.b₂ + (s+2)^2*a.b₁ + 2*n*(s+2)*(s+1)*a.b₀
  let c := a.choose * w / (s+1)
  let u := a.num * (2*n) * k w + T m n w * (H m)^s * a.b₀ * a.choose * a.den
  ⟨a.b₁,a.b₂,b,c,u,a.den*k w⟩

def run (m n : Nat) : Nat → State
  | 0 => init
  | s+1 => step m n s (run m n s)

def bound (m n : Nat) : Prop :=
  let a := run m n (m+1)
  m^3*a.num^2 < 4*(a.den * 8 * (H m)^m * (2*n)^m)^2

instance (m n : Nat) : Decidable (bound m n) := by unfold bound; infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def check (m : Nat) : Bool := decide (bound m (n₀ m))

def segment (lo : Nat) : Nat → Bool
  | 0 => true
  | i+1 => check (lo+i) && segment lo i

theorem segment_bound (lo len : Nat) (h : segment lo len = true)
    (m : Nat) (hm : lo ≤ m) (hm' : m < lo + len) : bound m (n₀ m) := by
  induction len with
  | zero => omega
  | succ i ih =>
    simp only [segment, Bool.and_eq_true, check, decide_eq_true_eq] at h
    exact if e : m = lo + i then e.symm ▸ h.1 else ih h.2 (by omega)

theorem join (lo n k : Nat) (h : segment lo n = true)
    (h' : segment (lo+n) k = true) : segment lo (n+k) = true := by
  induction k with
  | zero => exact h
  | succ j ih =>
    simp only [Nat.add_assoc, segment, Bool.and_eq_true] at h' ⊢
    exact ⟨h'.1, ih h'.2⟩

end QProof.Tail

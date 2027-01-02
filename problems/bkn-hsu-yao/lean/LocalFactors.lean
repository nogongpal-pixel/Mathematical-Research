/-
Model ID: GPT-6 (exact ID unavailable)
No finite poles for a rational generating series implies finite support.
An individual factor 1-at acts, up to a harmless initial term, by
the difference u(n+1) - a u(n). A pole at a⁻¹ is avoided if some
denominator with no occurrence of a clears the sequence.
-/
import Anchored
namespace BKN.LocalFactors

variable {A R : Type}

structure LinearFactor (s : Anchored.Ops A) (R : Type) where
  diff : R → A → A → A
  zero : ∀ a, diff a s.zero s.zero = s.zero
  commute : ∀ a b x y z,
    diff a (diff b z y) (diff b y x) = diff b (diff a z y) (diff a y x)
  separate : ∀ a b x y, b ≠ a → diff a y x = s.zero → diff b y x = s.zero →
    x = s.zero

namespace LinearFactor
variable {s : Anchored.Ops A} (d : LinearFactor s R)

def step (a : R) (u : Nat → A) (n : Nat) := d.diff a (u (n+1)) (u n)

def factors : List R → (Nat → A) → Nat → A
  | [], u => u
  | a::l, u => factors l (d.step a u)

def Rational (u : Nat → A) := ∃ l, s.Ends (d.factors l u)

def Regular (u : Nat → A) (a : R) :=
  ∃ l, (∀ b, b ∈ l → b ≠ a) ∧ s.Ends (d.factors l u)

theorem move (a : R) : ∀ l u v, (∀ n, d.step a u n = v n) →
    ∀ n, d.step a (d.factors l u) n = d.factors l v n
  | [], _, _, h, _ => h _
  | b::l, u, v, h, n =>
    move a l (d.step b u) (d.step b v) (fun j =>
      (d.commute a b (u j) (u (j+1)) (u (j+1+1))).trans
        ((congrArg (fun x => d.diff b x (d.step a u j)) (h (j+1))).trans
          (congrArg (d.diff b _) (h j)))) n

theorem transport {u v : Nat → A} (h : s.Ends u) (e : ∀ n, u n = v n) :
    s.Ends v :=
  let ⟨N,hN⟩ := h
  ⟨N,fun j => (e (j+N)).symm.trans (hN j)⟩

theorem finiteStep (a : R) {u : Nat → A} (h : s.Ends u) : s.Ends (d.step a u) :=
  let ⟨N,hN⟩ := h
  ⟨N,fun j =>
    let f := (congrArg u (Nat.add_right_comm j N 1)).trans (hN (j+1))
    (congrArg (fun x => d.diff a x (u (j+N))) f).trans
      ((congrArg (d.diff a s.zero) (hN j)).trans (d.zero a))⟩

theorem two {a b : R} {u : Nat → A} (ne : b ≠ a)
    (h : s.Ends (d.step a u)) (g : s.Ends (d.step b u)) : s.Ends u :=
  let ⟨M,hM⟩ := h
  let ⟨N,hN⟩ := g
  ⟨M+N,fun j =>
    let w := (Nat.add_assoc j M N).symm
    let x := (congrArg (d.step a u) (w.trans (Nat.add_right_comm j M N))).trans (hM (j+N))
    let y := (congrArg (d.step b u) w).trans (hN (j+M))
    d.separate a b _ _ ne x y⟩

theorem cancel (a : R) :
    ∀ l u, (∀ b, b ∈ l → b ≠ a) → s.Ends (d.step a u) → s.Ends (d.factors l u) → s.Ends u
  | [], _, _, _, g => g
  | b::l, u, ne, h, g =>
    let t := transport (d.finiteStep b h) (fun i => d.commute b a (u i) (u (i+1)) (u (i+1+1)))
    d.two (ne b (.head _)) h
      (cancel a l (d.step b u) (fun r hr => ne r (.tail _ hr)) t g)

theorem regularStep (a b : R) {u : Nat → A} (h : d.Regular u b) :
    d.Regular (d.step a u) b :=
  let ⟨l,ne,g⟩ := h
  ⟨l,ne,transport (d.finiteStep a g) (d.move a l u (d.step a u) (fun _ => rfl))⟩

private theorem reduce :
    ∀ l u, s.Ends (d.factors l u) → (∀ a, d.Regular u a) → s.Ends u
  | [], _, h, _ => h
  | a::l, u, h, g =>
    let ⟨r,ne,hr⟩ := g a
    d.cancel a r u ne (reduce l (d.step a u) h (fun b => d.regularStep a b (g b))) hr

theorem finite {u : Nat → A} (rat : d.Rational u) (reg : ∀ a, d.Regular u a) :
    s.Ends u :=
  let ⟨l,hl⟩ := rat
  d.reduce l u hl reg

theorem finite_iff {u : Nat → A} (rat : d.Rational u) :
    s.Ends u ↔ ∀ a, d.Regular u a :=
  ⟨fun h _ => ⟨[],(fun _ p => nomatch p),h⟩,d.finite rat⟩

end LinearFactor
end BKN.LocalFactors
#print axioms BKN.LocalFactors.LinearFactor.two
#print axioms BKN.LocalFactors.LinearFactor.finite_iff

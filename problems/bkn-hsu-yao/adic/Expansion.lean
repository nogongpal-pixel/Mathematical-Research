/-
Model ID: GPT-6 (exact ID unavailable)
Euler multiplication on actual complex sums. The torus variables are
u = X Y Z², v = Y⁻¹, w = Z⁻¹. The exponents are (d, d-m, 2d-n).
-/
import Obstruction

noncomputable section
namespace BKN.Five
open Scalars

def val (c : ℕ → ℂ) (z : ℂ) := ∑' n, c n * z^n
def PowSum (c : ℕ → ℂ) (z b : ℂ) := HasSum (fun n => c n * z^n) b

lemma PowSum.value {c z b} (h : PowSum c z b) : val c z = b :=
  HasSum.tsum_eq h

lemma sumZero (z : ℂ) : PowSum (fun _ => 0) z 0 :=
  HasSum.congr_fun hasSum_zero (fun _ => zero_mul _)

lemma PowSum.sub {c f z b a} (h : PowSum c z b) (g : PowSum f z a) :
    PowSum (fun n => c n - f n) z (b-a) :=
  (HasSum.sub h g).congr_fun (fun _ => sub_mul _ _ _)

lemma PowSum.scale {c z b} (h : PowSum c z b) (a : ℂ) :
    PowSum (fun n => c n * a) z (b*a) :=
  (HasSum.mul_right a h).congr_fun (fun _ => mul_right_comm _ _ _)

lemma PowSum.delay {c z b} (h : PowSum c z b) (i : ℕ) :
    PowSum (fun n => back 0 i n c) z (b*z^i) :=
  match i with
  | 0 => by simpa only [pow_zero, mul_one] using h
  | i+1 =>
    let tail := HasSum.mul_right z (h.delay i)
    let d : ℕ → ℂ := fun n => back 0 (i+1) n c * z^n
    (hasSum_nat_add_iff' (f := d) 1).mp
      (by simpa only [d, Finset.sum_range_one, back, zero_mul, sub_zero,
        pow_succ, mul_assoc] using tail)

abbrev Grid := ℕ → ℕ → ℂ

def GridSum (f : Grid) (v w s : ℂ) :=
  ∃ r : ℕ → ℂ, (∀ k, PowSum (f k) w (r k)) ∧ PowSum r v s

def evalGrid (f : Grid) (v w : ℂ) := val (fun k => val (f k) w) v

lemma GridSum.value {f v w s} (h : GridSum f v w s) : evalGrid f v w = s :=
  let ⟨_, hr, hs⟩ := h
  (congrArg (fun t => val t v) (funext fun k => (hr k).value)).trans hs.value

lemma GridSum.sub {f g v w s t} (h : GridSum f v w s) (h' : GridSum g v w t) :
    GridSum (fun k l => f k l - g k l) v w (s-t) :=
  let ⟨r, hr, hs⟩ := h
  let ⟨q, hq, ht⟩ := h'
  ⟨fun n => r n - q n, fun k => (hr k).sub (hq k), hs.sub ht⟩

def shift (i j : ℕ) (f : Grid) : Grid :=
  fun k l => back 0 i k (fun x => back 0 j l (f x))

lemma GridSum.shiftLeft {f v w s} (h : GridSum f v w s) (i : ℕ) :
    GridSum (fun k l => back 0 i k (fun x => f x l)) v w (s*v^i) :=
  let ⟨r, hr, hs⟩ := h
  let aux : ∀ a k : ℕ, PowSum (fun l => back 0 a k (fun x => f x l)) w (back 0 a k r) :=
    fun a => Nat.rec (motive := fun t => ∀ k, PowSum
      (fun l => back 0 t k (fun x => f x l)) w (back 0 t k r))
      hr (fun _ ih k => match k with
        | 0 => sumZero _
        | n+1 => ih n) a
  ⟨_, aux i, hs.delay i⟩

lemma GridSum.shiftBoth {f v w s} (h : GridSum f v w s) (i j : ℕ) :
    GridSum (shift i j f) v w (s*w^j*v^i) :=
  let ⟨r, hr, hs⟩ := h
  let right : GridSum (fun k l => back 0 j l (f k)) v w (s*w^j) :=
    ⟨fun k => r k * w^j, fun k => (hr k).delay j, hs.scale _⟩
  right.shiftLeft i

def Expansion (f : Series ℂ) (u v w s : ℂ) :=
  ∃ r : ℕ → ℂ, (∀ d, GridSum (f d) v w (r d)) ∧ PowSum r u s

lemma Expansion.canonical {f u v w s} (h : Expansion f u v w s) :
    PowSum (fun d => evalGrid (f d) v w) u s :=
  let ⟨r,hr,hs⟩ := h
  (show (fun d => evalGrid (f d) v w) = r from funext fun d => (hr d).value).symm ▸ hs

def binom (u v w : ℂ) (i j : ℕ) : ℂ := 1 - w^j*v^i*u

lemma Expansion.factor {f u v w s} (h : Expansion f u v w s)
    {a : ℂ} (ha : a ≠ 0) (i j : ℕ) :
    Expansion ((data a ha).factor i j f) u v w (s * binom u v w i j) :=
  let ⟨r,hr,hs⟩ := h
  let c := fun d => back (0:ℂ) 1 d (fun t => r t*w^j*v^i)
  let shifted : PowSum c u (s*w^j*v^i*u) :=
    by simpa only [pow_one] using (((hs.scale (w^j)).scale (v^i)).delay 1)
  let row : ∀ d, GridSum ((data a ha).factor i j f d) v w (r d - c d)
    | 0 => by simpa only [c, back, sub_zero] using hr 0
    | d+1 => (hr (d+1)).sub ((hr d).shiftBoth i j)
  ⟨fun d => r d - c d, row, by simpa only [binom, mul_sub, mul_one, mul_assoc] using hs.sub shifted⟩

/-- The product of the eight inverse local factors, including the repeated one. -/
def polynomial (u v w : ℂ) : ℂ :=
  binom u v w 0 2 * binom u v w 1 0 * binom u v w 1 1 * binom u v w 1 2 *
  binom u v w 1 3 * binom u v w 1 4 * binom u v w 1 2 * binom u v w 2 2

lemma Expansion.euler {f u v w s} (h : Expansion f u v w s) {a : ℂ} (ha : a ≠ 0) :
    Expansion ((data a ha).euler f) u v w (s * polynomial u v w) :=
  let h₁ := (h.factor ha 0 2).factor ha 1 0
  let h₂ := (h₁.factor ha 1 1).factor ha 1 2
  let h₃ := (h₂.factor ha 1 3).factor ha 1 4
  let h₄ := (h₃.factor ha 1 2).factor ha 2 2
  by simpa only [polynomial, mul_assoc] using h₄

end BKN.Five
#print axioms BKN.Five.Expansion.euler

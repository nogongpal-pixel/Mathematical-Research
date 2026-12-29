import BoardWalk

/-! # Weighted greedy rule on the actual matching board

An input assigns the rational weight w(e)/D to an edge. The two labels
of e have loads λ₁, λ₂. At time i a free edge receives score proportional
to w(e)/((1−i λ₁/k)(1−i λ₂/k)). The primary factor (1−i/k)^−2
is common to all choices. All denominators are cleared exactly.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensGrowth QueensChain

structure Density (k : Nat) where
  D : Nat
  pos : 0 < D
  w : Cell → Nat
  lower : ∀ e ∈ edges k, D ≤ w e * (2*k)^3
  monitor : List Cell → Bool := fun _ => false

variable {k : Nat} (f : Density k) (c : Int)

def load (d : Int) := QueensChain.total (edges k) (fun e =>
  if Label c e d then f.w e else 0)

def first (e : Cell) : Int := e.2 - e.1
def second (c : Int) (e : Cell) : Int := e.1 + e.2 - c

def Strict : Prop := ∀ d, load f c d < f.D

def residual (i : Nat) (d : Int) := max 1 (k*f.D - i*load f c d)

def den (i : Nat) (e : Cell) :=
  residual f c i (first e) * residual f c i (second c e)

def common (i : Nat) := mult (edges k) (den f c i)

def score (i : Nat) (e : Cell) := f.w e * (common f c i / den f c i e)

theorem residual_exact (s : Strict f c) {i : Nat} (hi : i < k) (d : Int) :
    residual f c i d = k*f.D - i*load f c d := by
  have h := Nat.mul_lt_mul_of_lt_of_le hi (Nat.le_of_lt (s d)) f.pos
  unfold residual
  omega

theorem den_pos (i : Nat) (e : Cell) : 0 < den f c i e :=
  Nat.mul_pos (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem common_pos (i : Nat) : 0 < common f c i :=
  mult_pos (fun e _ => den_pos f c i e)

theorem weight_pos {e : Cell} (he : e ∈ edges k) : 0 < f.w e :=
  Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le f.pos (f.lower e he))

theorem cleared (i : Nat) {e : Cell} (he : e ∈ edges k) :
    den f c i e * score f c i e = f.w e * common f c i := by
  have h : den f c i e ∣ common f c i := divides_prod (List.mem_map.mpr ⟨e,he,rfl⟩)
  rw [score, Nat.mul_left_comm, Nat.mul_div_cancel' h]

theorem score_pos : PositiveScore k (score f c) := by
  intro i e he
  have h := Nat.mul_pos (weight_pos f he) (common_pos f c i)
  rw [← cleared f c i he] at h
  exact Nat.pos_of_mul_pos_left h

def coefficient := k^2 * (k*f.D)^2

def floorTerm (i : Nat) := (width k - 1) * k * f.D * (k-i)^2

def unit := width k * coefficient f

def base (_i : Nat) (e : Cell) := unit f * max 1 (f.w e)

def lower (i : Nat) (e : Cell) :=
  if e ∈ edges k then max (base f i e) (floorTerm f i * den f c i e) else base f i e

def Z (p : List Cell) :=
  QueensChain.total (boardMoves k c (fun _ => false) p) (score f c p.length)

/-- Stop if the normalized sum falls below (1−1/width)k. -/
def stop (p : List Cell) : Bool :=
  f.monitor p || decide (unit f * Z f c p < floorTerm f p.length * common f c p.length)

def law : Law Cell := boardLaw k c (score f c) (stop f c) (score_pos f c)

end QueensGreedy

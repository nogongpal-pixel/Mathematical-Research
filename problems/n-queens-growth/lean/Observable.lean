import GridLimit
import BalancedSum
import InitialCheck

/-!
# Local inequalities in the units of the vertex observables

a Z is M times the normalized total weight divided by k. The identity
in ScaleAt fixes a by cross multiplication. The inequalities for a
single vertex are required only when it lies in a currently legal edge.
-/
namespace QueensGreedy
open QueensGrowth QueensGeometry QueensWalk QueensSwitch QueensCompletion
open QueensTrack (Signal Path peak)
variable {k M a E i H : Nat} {c : Int} {f : Density k} {p : Path}

def ScaleAt (f : Density k) (c : Int) (i M a : Nat) :=
  (k-i)^2 * common f c i * a = k^3 * f.D * M

theorem coefficient_identity (h : ScaleAt f c i M a) :
    k*f.D * (k-i)^2 * common f c i * a = coefficient f * M := by
  unfold ScaleAt at h
  calc
    _ = k*f.D * ((k-i)^2 * common f c i * a) := by ac_rfl
    _ = _ := by rw [h,coefficient,Nat.pow_succ k 2,Nat.pow_two (k*f.D)]; ac_rfl

def smallPrimary (f : Density k) (c : Int) (p : Path) (M a E : Nat) (j : Int) :=
  a * ((k-p.length) * primaryScore (moves k c p) (score f c p.length) j) ≤ M*1 + 1*E

def smallLabel (f : Density k) (c : Int) (p : Path) (M a E : Nat) (j : Int) :=
  a * (residual f c p.length j * labelScore c (moves k c p) (score f c p.length) j) ≤
    M * load f c j + f.D * E

structure VertexEstimate (f : Density k) (c : Int) (p : Path) (M a E : Nat) : Prop where
  scale : ScaleAt f c p.length M a
  low : M ≤ a * Z f c p + E
  high : a * Z f c p ≤ M + E
  free : ∀ e ∈ moves k c p, smallPrimary f c p M a E e.1 ∧ smallPrimary f c p M a E e.2 ∧
    smallLabel f c p M a E (first e) ∧ smallLabel f c p M a E (second c e)

def fieldSize (H : Nat) := H*(H+1)^2
def maxError (xs : List Signal) (p : Path) := peak xs (fun g => (g p).natAbs)

def OneStep (f : Density k) (c : Int) (H M : Nat) (xs : List Signal) :=
  ∀ p : Path, Pack k c p → p.length < steps k → (∀ e ∈ p, e.1 < e.2) →
    8*width k^16 * maxError xs p ≤ M →
    (p ≠ [] → ∃ a, VertexEstimate f c p M a (maxError xs p)) ∧
    (∀ g ∈ xs, ∀ e ∈ moves k c p, (moveChange g p e).natAbs * (k-p.length)^2 ≤
      (12*fieldSize H*k + 28*(k-p.length))*M) ∧
    (∀ g ∈ xs, (moveSum (rawRule f c) g p).natAbs * (k-p.length)^2 ≤
      Z f c p * (24*maxError xs p*(k-p.length) + 452*fieldSize H*M))

def VertexInput (c : Int) : Prop :=
  ∀ H, 0 < H → Eventually (fun k => ∀ f : Density k, Balanced f c H →
    ∃ (M B : Nat) (xs : List Signal), 0 < M ∧ 0 < B ∧
      k*B = 64*fieldSize H*width k^4*M ∧ xs.length ≤ (2*k+1)^3 ∧
      (∀ g ∈ xs, (g []).natAbs ≤ B) ∧ OneStep f c H M xs)

theorem initial_ready (b : Balanced f c H) (big : 8*H*(width k)^14 ≤ k) (hk : 0 < k) :
    tracking f c [] = false ∧ floorTerm f 0 * common f c 0 ≤ unit f * Z f c [] :=
  initial_check b (b.sum hk) big hk

theorem starts (H : Nat) : Eventually (fun k => ∀ (f : Density k) (c : Int),
    Balanced f c H →
    tracking f c [] = false ∧ floorTerm f 0 * common f c 0 ≤ unit f * Z f c []) := by
  obtain ⟨N,r⟩ := eventual_initial H
  exact ⟨N+1,fun k hk f c b => r k (by omega) f c b (b.sum (by omega))⟩

#print axioms starts
end QueensGreedy

import Variational
import DummyEnergy

/-!
# Remaining upper variational comparison

Only real-edge marginals and unused-label marginals appear in the
comparison. They are integer numerators over N, the size of the ordered
sample space. No grid approximation or continuum theorem is assumed
inside the proofs.
-/
namespace QueensUpper
open QueensGrowth QueensShift QueensPadding

def numerator (k N : Nat) := volume k N * ((2*k)^(2*k))^3
def profileMoment (k : Nat) (c : Int) := (realEnergy k c * slackEnergy k c)^3

/-- The missing variational estimate in finite, exponentiated form. -/
def ProfileBound (k : Nat) (c : Int) (m : Nat) : Prop :=
  let N := (ordered k c).length
  let d := 16*m
  (numerator k N ^ d)^N ≤
    ((2^k * Q (orderNat k c) ^ (4*m))^3 * penalty k ^ d)^N * profileMoment k c ^ d

def ProfileInput (c : Int) : Prop :=
  ∀ m, 0 < m → Eventually (fun k => ProfileBound k c m)

variable {k m d D : Nat} {c : Int}

theorem clear_slack (hc : c=0 ∨ c=1) (k d : Nat) {x : Nat}
    (h : (numerator k (ordered k c).length ^ d)^(ordered k c).length ≤
      x * profileMoment k c ^ d) :
    (volume k (ordered k c).length ^ d)^(ordered k c).length ≤
      x * (energy k c ^ 3) ^ d := by
  let N := (ordered k c).length
  let f := (2*k)^(2*k)
  have p : 0 < f := by
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k => exact Nat.pow_pos (by omega)
  have g : profileMoment k c = (energy k c ^ 3) * (f^3)^N := by
    rw [profileMoment, ← energy_split hc k, Nat.mul_pow, Nat.mul_comm _ (2*k),
      Nat.pow_mul (2*k), pow_flip _ N]
  apply Nat.le_of_mul_le_mul_right (c := ((f^3)^d)^N) _
    (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos p)))
  rw [numerator, Nat.mul_pow (volume _ _), Nat.mul_pow (volume _ _ ^ d), g,
    Nat.mul_pow (energy _ _ ^ 3), pow_flip (f^3) N, ← Nat.mul_assoc] at h
  exact h

theorem bridge {X R E V u y d N : Nat} (pN : 0 < N) (pR : 0 < R) (pE : 0 < E)
    (a : ((X * R)^d)^N * E^d ≤ (u * V^d)^N)
    (b : (V^d)^N ≤ (y * R^d)^N * E^d) : X^d ≤ u*y := by
  have h := Nat.le_trans a (by
    rw [Nat.mul_pow u]
    exact Nat.mul_le_mul_left (u^N) b)
  rw [Nat.mul_pow X, Nat.mul_pow (X^d), Nat.mul_pow y, ← Nat.mul_assoc (u^N),
    ← Nat.mul_assoc (u^N), ← Nat.mul_pow u y] at h
  exact le_pow_cancel pN
    (Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right h (Nat.pow_pos pE))
      (Nat.pow_pos (Nat.pow_pos pR)))

theorem upper_profile (hc : c=0 ∨ c=1) (hm : 0 < m) (hk : scale (16*m) ≤ k)
    (hk' : 4 ≤ k) (lo : k^k ≤ D^k * B k c)
    (large : (massBase D)^threshold (16*m) ≤ k)
    (h : ProfileBound k c m) :
    A k c ^ (8*m) ≤ 2^k * target k c m := by
  have hd : 0 < 16*m := by omega
  have pos : 0 < penalty k := Nat.mul_pos (Nat.pow_pos (fact_pos _))
    (Nat.pow_pos (Nat.pow_pos (by omega)))
  have a := finite_upper hc hd hk hk' lo large
  have b := clear_slack hc k (16*m)
    (x := ((2^k * Q (orderNat k c) ^ (4*m))^3 * penalty k ^ (16*m))^(ordered k c).length) h
  have hh := bridge (ord_pos hc hk') pos (Nat.pow_pos (energy_pos k c)) a b
  rw [pow_flip (A k c), ← Nat.mul_pow] at hh
  have h' := le_pow_cancel (by decide : 0 < 3) hh
  apply le_pow_cancel (d := 2) (by decide)
  rw [← Nat.pow_mul (A k c), show 8*m*2=16*m by omega, target, Nat.mul_pow (2^k),
    ← Nat.pow_mul (Q _), show 2*m*2 = 4*m by omega, Nat.pow_two (2^k), Nat.mul_assoc]
  exact h'

#print axioms upper_profile
end QueensUpper

import GridCancel

namespace QueensGrid
open QueensGrowth QueensUpper QueensPerm QueensPadding

theorem merge {A B X Y E R N p : Nat} (pos : 0 < B)
    (h : (A^p)^N ≤ R^N * ((B^p)^N * (E^4)^p))
    (g : X^4 * B^3 ≤ A^3 * Y^4) :
    (X^(4*p))^N ≤ (R^3 * Y^(4*p))^N * (E^3)^(4*p) := by
  have hg := Nat.pow_le_pow_left (Nat.pow_le_pow_left g p) N
  rw [Nat.mul_pow,Nat.mul_pow (A^3),Nat.mul_pow ((X^4)^p),Nat.mul_pow ((A^3)^p),
      pow_flip A 3 p, pow_flip (A^p) 3 N, pow_flip B 3 p, pow_flip (B^p) 3 N,
      ← Nat.pow_mul X, ← Nat.pow_mul Y] at hg
  apply Nat.le_of_mul_le_mul_right (c := ((B^p)^N)^3) _
    (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos pos)))
  refine Nat.le_trans hg (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)) ?_)
  rw [Nat.mul_pow, Nat.mul_pow ((B^p)^N), pow_flip R N, Nat.mul_pow (R^3),
      ← Nat.pow_mul E 4 p, pow_flip E (4*p)]
  exact Nat.le_of_eq (by ac_rfl)

variable {k m N n : Nat} {c : Int}

theorem grid_to_profile (hc : c = 0 ∨ c = 1) (hk : 4 ≤ k)
    (ord : OrdinaryBoundAt (orderNat k c) (5*(4*m)))
    {X : Matrix} (ok : Admissible (orderNat k c) (2*(ordered k c).length) X)
    (em : let N := (ordered k c).length
          gridMoment (4*k) (2*N) X = (realEnergy k c * slackEnergy k c)^8 * (
            2^(16*k*N) * (2*N)^((1+c.toNat)*(2*N)))) :
    ProfileBound k c m := by
  let n := orderNat k c
  let N := (ordered k c).length
  let E := realEnergy k c * slackEnergy k c
  let U := 2^k * N^(3*k)
  let t := 2^(16*k*N) * (2*N)^((1+c.toNat)*(2*N))
  have hn : n = 4*k ∨ n = 4*k+1 := by unfold n orderNat; omega
  have hn' : n/2 = (4*k)/2 := by omega
  have e₁ : adjDen n = adjDen (4*k) := by simp only [adjDen,hn']
  have e₂ : adjNum n = adjNum (4*k) := by simp only [adjNum,hn']
  have s : 4*(4*k) + 2 - n = 12*k + (1+c.toNat) := by unfold n orderNat; omega
  have pos : 0 < 2*N := Nat.mul_pos (by decide) (ord_pos hc hk)
  have pt : 0 < t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pos)
  have a := normalize (p := 4*m) k (show n ≤ 5*k by omega)
    (ord _ pos X ok (4*k) (by change n-1 ≤ 4*k; omega) (by change 4*k ≤ n; omega))
  have hb : gridMoment (4*k) (2*N) X = E^8 * t := em
  have h := strip (U := U) pt (entropy_mass s) hb a
  rw [e₁,e₂] at h
  have pp : 0 < adjDen (4*k) := by
    unfold adjDen
    exact Nat.pow_pos (Nat.pow_pos (by omega))
  have b := merge pp h (adjust (by omega : 0<k) N)
  rw [show 4*(4*m)=16*m by omega] at b
  exact b

#print axioms grid_to_profile
end QueensGrid

import GridPrice
import Transfer

/-!
# The upper side of the grid cut, without a counting hypothesis

The expensive exposure estimate uses k^k ≤ D^k B. When this fails,
comparison with the price of the grid is already immediate. Thus the
upper half of the root test requires no input about the greedy walk,
ordinary solution counts or toroidal solutions.
-/
namespace QueensGrid
open QueensGrowth QueensUpper QueensShift QueensPadding QueensPerm

variable {c : Int} {k m x y : Nat}

theorem price_finite {D q : Nat} (hc : c=0 ∨ c=1)
    (hm : 0<m) (hk : 4 ≤ k) (hs : scale (16*m) ≤ k) (coarse : k^k ≤ D^k * B k c)
    (large : (massBase D)^threshold (16*m) ≤ k)
    (ord : let n := orderNat k c
           let W := 2*(ordered k c).length
           (massPower n (4*k) W * (adjNum n)^W)^(5*(4*m)) ≤
             (2^n)^W * (gridMoment (4*k) W (lifted k c) * (adjDen n)^W * q^W)^(5*(4*m))) :
    (A k c ^ 4)^m ≤ 2^k * q^m := by
  let n := orderNat k c
  let N := (ordered k c).length
  let E := realEnergy k c * slackEnergy k c
  let t := 2^(16*k*N) * (2*N)^((1+c.toNat)*(2*N))
  have hn : n = 4*k ∨ n = 4*k+1 := by unfold n orderNat; omega
  have half : n/2 = (4*k)/2 := by omega
  have s : 4*(4*k) + 2 - n = 12*k + (1+c.toNat) := by unfold n orderNat; omega
  have pos : 0 < 2*N := Nat.mul_pos (by decide) (ord_pos hc hk)
  have pt : 0 < t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos pos)
  have a := normalize (p := 4*m) k (show n ≤ 5*k by omega) ord
  have h := strip pt (entropy_mass s) (lifted_moment hc k) a
  have e₁ : adjDen n = adjDen (4*k) := by simp only [adjDen,half]
  have e₂ : adjNum n = adjNum (4*k) := by simp only [adjNum,half]
  rw [e₁,e₂] at h
  have pp : 0 < adjDen (4*k) := Nat.pow_pos (Nat.pow_pos (by omega))
  have est := merge pp h (adjust (by omega : 0<k) N)
  rw [show 4*(4*m)=16*m by omega] at est
  have up := clear_slack hc k (16*m)
    (x := ((2^k * q^(4*m))^3 * penalty k^(16*m))^N) est
  have positive : 0 < penalty k := Nat.mul_pos (Nat.pow_pos (fact_pos _))
    (Nat.pow_pos (Nat.pow_pos (by omega)))
  have hh := bridge (ord_pos hc hk) positive (Nat.pow_pos (energy_pos k c))
    (finite_upper hc (by omega : 0 < 16*m) hs hk coarse large) up
  rw [pow_flip (A k c), ← Nat.mul_pow] at hh
  have h' := le_pow_cancel (by decide : 0 < 3) hh
  apply le_pow_cancel (d := 4) (by decide)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul q,
    Nat.mul_comm m 4,show 4*(4*m) = 16*m by omega]
  rw [← Nat.mul_assoc, ← Nat.pow_two (2^k)] at h'
  exact Nat.le_trans h' (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (Nat.pow_pos (by decide)) (by decide)))

theorem price_rate (hc : c=0 ∨ c=1) (hx : 0 < x) (hy : 0 < y) (bound : Covers x y)
    (hm : 0 < m) :
    Eventually fun k =>
      let n := orderNat k c
      (A k c ^ 4)^m ≤ 2^k * (roundUp x y n ^ n)^m := by
  obtain ⟨M,hM⟩ := up_grid hy bound (by omega : 0 < 5*(4*m))
  let L := (massBase (2*y))^threshold (16*m)
  let V := scale (16*m)
  refine ⟨max (max 4 M) (max L V), ?_⟩
  intro k hk
  have hk' : 4 ≤ k := by omega
  let n := orderNat k c
  have hn : n = 4*k ∨ n = 4*k+1 := by unfold n orderNat; omega
  by_cases lo : k^k ≤ (2*y)^k * B k c
  · apply price_finite hc hm hk' (by change V ≤ k; omega) lo (by change L ≤ k; omega)
    exact hM n (by omega) _ (Nat.mul_pos (by decide) (ord_pos hc hk'))
      _ (lifted_admissible hc k) _ (by omega) (by omega)
  · have small : A k c ≤ roundUp x y n ^ k := by
      apply Nat.le_of_mul_le_mul_left (c := y^k) _ (Nat.pow_pos hy)
      rw [factor,Nat.mul_left_comm,← Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow]
      exact Nat.le_trans (Nat.le_of_not_ge lo) (Nat.pow_le_pow_left
        (Nat.le_trans (show k ≤ x*n from Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hx))
          (up_ge hy)) _)
    refine Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left small _) _) ?_
    rw [← Nat.pow_mul (roundUp x y n)]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (Nat.succ_pos _)
      (show k*4 ≤ n by omega)) _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

#print axioms price_rate
end QueensGrid

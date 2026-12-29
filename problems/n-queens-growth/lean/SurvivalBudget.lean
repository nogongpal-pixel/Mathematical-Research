import KernelSurvival
import WeightLabels

/-! # Explicit error budget for the survival comparison

W = width k. A per-step loss M/(k W^12) and a total mass of
exceptional histories at most M/k² leave room for the normalization
error 1/W⁴. The lower bound on P_i here even permits saturated labels.
-/
namespace QueensGreedy
open QueensGrowth QueensChain QueensOrient
variable {k W M : Nat}

theorem auxiliary {d : Nat} (hw : 8 ≤ W) (hk : W^20 ≤ k) (hd : d ≤ 20) : W^d ≤ k :=
  Nat.le_trans (Nat.pow_le_pow_right (by omega) hd) hk

theorem half_floor {A B : Nat} (hb : 0 < B) (h : B ≤ A) :
    A ≤ 2*B * (A/B) := by
  have a := Nat.mod_add_div A B
  have b := Nat.mod_lt A hb
  have c : 1 ≤ A/B := (Nat.le_div_iff_mul_le hb).mpr (by simpa using h)
  have e := Nat.le_mul_of_pos_right B c
  rw [Nat.mul_assoc]
  omega

def allowance (W M : Nat) := M / (4*W^2)
def tolerance (W k M : Nat) := M / (k*W^12)

theorem scaled_allowance (hw : 8 ≤ W) (hk : W^20 ≤ k) (hm : k^2 ≤ M) :
    3*M ≤ (W^4+1)*allowance W M := by
  have p : 0 < W := by omega
  have pw : 64 ≤ W^2 := Nat.pow_le_pow_left hw 2
  have pw4 : W^4 ≤ k := auxiliary hw hk (by decide)
  have kpos : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos p) hk
  have a : k ≤ M := Nat.le_trans (by simpa using
    (Nat.pow_le_pow_right kpos (show 1 ≤ 2 by decide))) hm
  have b : 24*W^2 ≤ W^4 := by
    rw [show 4=2+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have small : 4*W^2 ≤ M := by omega
  have g := half_floor (Nat.mul_pos (by decide : 0<4) (Nat.pow_pos p)) small
  refine Nat.le_trans (Nat.mul_le_mul_left 3 g) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem accumulate_tol {i : Nat} (hk : W^12 ≤ k) (hi : i < k)
    (errors : Nat → Nat) (small : ∀ j ≤ i, errors j * k^2 ≤ M) :
    (QueensChain.total (List.range i) (fun j => tolerance W k M + errors j)
      + errors i) * W^12 ≤ 2*M := by
  have err (j) (hj : j ≤ i) : (tolerance W k M + errors j) * (k*W^12) ≤ 2*M := by
    rw [Nat.add_mul,Nat.two_mul]
    refine Nat.add_le_add (Nat.div_mul_le_self _ _) ?_
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_left k hk) (Nat.le_of_eq (Nat.pow_two k).symm))) (small _ hj)
  have a : QueensChain.total (List.range (i+1)) (fun j =>
      (tolerance W k M + errors j) * (k*W^12)) ≤
      QueensChain.total (List.range (i+1)) (fun _ => 2*M) :=
    total_le fun j h => err j (Nat.le_of_lt_succ (List.mem_range.mp h))
  rw [total_mul,total_const,List.length_range, List.range_succ, QueensUpper.total_append,
      total_cons,total_nil,Nat.add_zero] at a
  apply Nat.le_of_mul_le_mul_right (c := k) _ (by omega)
  rw [Nat.mul_assoc,Nat.mul_comm (W^12)]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_add_left _ (tolerance W k M)) _)) ?_
  exact Nat.le_trans a (by rw [Nat.mul_comm (2*M)]; exact Nat.mul_le_mul_right _ hi)

theorem absorb_errors {C P S : Nat} (hw : 8 ≤ W) (hk : W^20 ≤ k) (hm : k^2 ≤ M)
    (hP : C ≤ W^8*P) (hS : S*W^12 ≤ 2*M) :
    (W^4+1)*(M-allowance W M)*P + W^4*C*S ≤ W^4*(M*P) := by
  have a : W^4*C*S ≤ (2*M)*P := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)) ?_
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ hS)
    rw [show 12 = 4+8 by decide,Nat.pow_add]
    exact Nat.le_of_eq (by ac_rfl)
  have b := scaled_allowance hw hk hm
  have ha : allowance W M ≤ M := Nat.div_le_self _ _
  have c : (W^4+1)*(M-allowance W M) + 2*M ≤ W^4*M := by
    rw [Nat.mul_sub]
    have g := Nat.mul_le_mul_left (W^4+1) ha
    rw [Nat.succ_mul (W^4) M] at g ⊢
    omega
  refine Nat.le_trans (Nat.add_le_add_left a _) ?_
  rw [← Nat.add_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ c

end QueensGreedy

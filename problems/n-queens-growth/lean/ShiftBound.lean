import Shift
import Sums

namespace QueensShift
open QueensGrowth QueensPerm QueensChain

def scale (d : Nat) := 8*d * (48*d+1)
def offset (k d : Nat) := k / scale d
def threshold (d : Nat) := (6*scale d)^4

theorem main_power (k d : Nat) :
    ((48*d+1)^(3*k))^(8*d) ≤ 2^k * ((48*d)^(3*k))^(8*d) := by
  have h := Nat.pow_le_pow_left (doubling (n := 3*(8*d)) (L := 48*d) (by omega)) k
  rw [Nat.mul_pow] at h
  rw [← Nat.pow_mul, ← Nat.pow_mul (48*d), Nat.mul_right_comm 3 k, Nat.pow_mul, Nat.pow_mul (48*d)]
  exact h

theorem tail_power (k d : Nat) :
    ((48*d+1)^offset k d)^(8*d) ≤ 2^k := by
  have h := Nat.le_of_lt (Nat.lt_two_pow_self (n := 48*d+1))
  calc
    _ ≤ ((2^(48*d+1)) ^ offset k d)^(8*d) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _
    _ ≤ _ := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, show (48*d+1)*(offset k d*(8*d)) =
        offset k d * scale d by unfold scale; ac_rfl]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

theorem shifted_bound (k : Nat) {d : Nat} (hd : 0 < d) :
    rise (offset k d) (3*k) ^ (4*d) ≤ 2^k * fact (3*k) ^ (4*d) := by
  apply le_pow_cancel (d := 2) (by decide)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul (fact _), show 4*d*2 = 8*d by omega]
  apply Nat.le_of_mul_le_mul_right (c := ((48*d)^(3*k))^(8*d)) _
    (Nat.pow_pos (Nat.pow_pos (by omega)))
  have h := Nat.pow_le_pow_left (shifted (3*k) (offset k d) (48*d)) (8*d)
  rw [Nat.mul_pow, Nat.mul_pow (fact _), Nat.pow_add, Nat.mul_pow ((_+1)^(3*k))] at h
  refine Nat.le_trans h ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (main_power k d) (tail_power k d))) ?_
  rw [Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem offset_le {k d : Nat} (hd : 0 < d) (hk : scale d ≤ k) :
    3*k ≤ 6*scale d * offset k d := by
  have h0 : 0 < scale d := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h1 : scale d ≤ scale d * offset k d :=
    Nat.le_mul_of_pos_right _ ((Nat.le_div_iff_mul_le h0).mpr (by simpa using hk))
  have h2 := Nat.mod_add_div k (scale d)
  have h3 := Nat.mod_lt k h0
  rw [Nat.mul_assoc]
  unfold offset at *
  omega

theorem scale_error {E T k d : Nat} (hd : 0 < d) (hk : scale d ≤ k)
    (h : E * threshold d ≤ T) :
    E * (3*k)^4 ≤ T * (offset k d)^4 := by
  have a := Nat.mul_le_mul_left E (Nat.pow_le_pow_left (offset_le hd hk) 4)
  rw [Nat.mul_pow (6*scale d), ← Nat.mul_assoc] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right _ h)

theorem fourth (x y : Nat) : x^4 + y^4 ≤ (x+y)^4 := by
  have step : ∀ a b : Nat, a^2 + b^2 ≤ (a+b)^2 := by
    intro a b
    rw [Nat.pow_two,Nat.pow_two,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega
  rw [show 4 = 2*2 from rfl, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul]
  exact Nat.le_trans (step _ _) (Nat.pow_le_pow_left (step x y) _)

theorem normalizer_product (t T K : Nat) (z : Nat → Nat)
    (h : ∀ i < K, z i ≤ T*((K-i)+t)^4) :
    mult (List.range K) z ≤ T^K * (rise t K)^4 := by
  induction K generalizing z with
  | zero => simp [mult,rise]
  | succ K ih =>
    rw [List.range_succ_eq_map, mult_cons]
    have a := ih (fun j => z (j+1)) (fun j hj => by
      simpa only [Nat.succ_sub_succ_eq_sub] using h (j+1) (by omega))
    have b := h 0 (Nat.succ_pos _)
    rw [Nat.sub_zero] at b
    unfold mult at *
    rw [List.map_map]
    refine Nat.le_trans (Nat.mul_le_mul b a) ?_
    rw [Nat.pow_succ T, rise, Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)

end QueensShift

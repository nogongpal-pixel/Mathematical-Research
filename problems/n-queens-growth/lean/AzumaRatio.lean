import Tilt

/-! A batch of s steps costs at most one bit if 2sB² ≤ L².
A displacement of L units earns at least one bit. -/
namespace QueensAzuma

variable {L B T n h s : Nat}

theorem power_cross {a b i j : Nat} (h : a ≤ b) (len : i ≤ j) :
    b^i * a^j ≤ b^j * a^i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le len
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (a^i),← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d))

theorem tilt_above {r : Nat} {x : Int} (pos : 0 < L) (hx : x.natAbs ≤ r)
    (large : (T:Int) ≤ x) : base L^r * (L+1)^T ≤ tilt L r x * L^T := by
  let d := x.natAbs
  have hd : T ≤ d := by unfold d; omega
  have hr : d ≤ r := hx
  have he : x = (d:Int) := by unfold d; omega
  rw [he]
  apply Nat.le_of_mul_le_mul_right (c := L^d) _ (Nat.pow_pos pos)
  rw [Nat.mul_right_comm (tilt L r d),tilt_pos_ratio _ _ _ hr,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (power_cross (Nat.le_succ L) hd)

theorem gap_pos (hb : B < L) : 0 < L*L-B*B :=
  Nat.sub_pos_of_lt (Nat.mul_lt_mul_of_lt_of_lt hb hb)

theorem batch_loss (hb : B < L) (budget : 2*s*(B*B) ≤ L*L) :
    (L*L)^s ≤ 2*(L*L-B*B)^s := by
  have small := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hb)
  have u := power_upper (L*L-B*B) (B*B) s
  rw [Nat.sub_add_cancel small] at u
  have v := Nat.mul_le_mul_right ((L*L)^s) budget
  rw [Nat.mul_assoc 2 s, Nat.mul_assoc 2 (s*(B*B))] at v
  apply Nat.le_of_mul_le_mul_left (c := L*L) _ (Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_left_comm (L*L) 2]
  omega

theorem loss_factor (hb : B < L) (budget : 2*s*(B*B) ≤ L*L) (time : n ≤ s*h) :
    (L*L)^n ≤ 2^h * (L*L-B*B)^n := by
  have u := Nat.pow_le_pow_left (batch_loss hb budget) h
  rw [Nat.mul_pow 2,← Nat.pow_mul,← Nat.pow_mul] at u
  apply Nat.le_of_mul_le_mul_right (c := (L*L-B*B)^(s*h)) _ (Nat.pow_pos (gap_pos hb))
  refine Nat.le_trans (power_cross (Nat.sub_le _ _) time) ?_
  exact Nat.le_trans (Nat.mul_le_mul_right _ u) (Nat.le_of_eq (by ac_rfl))

theorem gain_factor (pos : 0 < L) (size : 2*h*L ≤ T) :
    2^h * 2^h * L^T ≤ (L+1)^T := by
  have u : 2*L^L ≤ (L+1)^L := by
    apply Nat.le_of_mul_le_mul_left (c := L) _ pos
    rw [← Nat.mul_assoc, Nat.mul_comm L 2, Nat.two_mul]
    exact power_lower L L
  have v := Nat.pow_le_pow_left u (2*h)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm L (2*h)] at v
  apply Nat.le_of_mul_le_mul_right (c := L^(2*h*L)) _ (Nat.pow_pos pos)
  rw [← Nat.pow_add,← Nat.two_mul,Nat.mul_right_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ v) ?_
  exact power_cross (Nat.le_succ L) size

theorem two_power_ratio (hb : B < L) (budget : 2*s*(B*B) ≤ L*L)
    (time : n ≤ s*h) (size : 2*h*L ≤ T) :
    2^h * ((L*L)^n * L^T) ≤ (L*L-B*B)^n * (L+1)^T := by
  calc
    _ ≤ 2^h * ((2^h * (L*L-B*B)^n) * L^T) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (loss_factor hb budget time))
    _ = (L*L-B*B)^n * (2^h * 2^h * L^T) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (gain_factor (by omega) size)

end QueensAzuma

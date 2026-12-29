import Std

/-! Integer arithmetic for an exponential supermartingale.
The potential tilt L r x is ((L+1)L)^r times (1+1/L)^x
when |x| ≤ r. This avoids division even at negative x. -/

namespace QueensAzuma

theorem power_lower (L n : Nat) : (L+n)*L^n ≤ L*(L+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (L+n)*L^n*L + L^n*L := by
        rw [← Nat.add_assoc,Nat.pow_succ,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      _ ≤ L*(L+1)^n*L + (L+1)^n*L :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ L) n))
      _ = _ := by rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_succ]; ac_rfl

theorem power_upper (Y D n : Nat) :
    (Y+D)*(Y+D)^n ≤ (Y+D)*Y^n + n*D*(Y+D)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((Y+D)*(Y+D)^n) * (Y+D) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ ((Y+D)*Y^n + n*D*(Y+D)^n) * (Y+D) := Nat.mul_le_mul_right _ ih
      _ = (Y+D)*Y^(n+1) + n*D*(Y+D)^(n+1) + D*((Y+D)*Y^n) := by
        rw [Nat.add_mul, Nat.mul_add ((Y+D)*Y^n),Nat.pow_succ, Nat.pow_succ]
        ac_rfl
      _ ≤ (Y+D)*Y^(n+1) + n*D*(Y+D)^(n+1) + D*((Y+D)*(Y+D)^n) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))) _
      _ = _ := by
        rw [Nat.succ_mul,Nat.add_mul (n*D),Nat.add_assoc,Nat.mul_comm (Y+D) ((Y+D)^n),
          ← Nat.pow_succ]

def base (L : Nat) := (L+1)*L

def tilt (L r : Nat) (x : Int) : Nat :=
  (L+1)^((r:Int)+x).toNat * L^((r:Int)-x).toNat

theorem tilt_zero (L r : Nat) : tilt L r 0 = base L ^ r := by
  simp [tilt,base,Nat.mul_pow]

theorem tilt_add {r s : Nat} {x y : Int} (L : Nat) (hx : x.natAbs ≤ r)
    (hy : y.natAbs ≤ s) :
    tilt L (r+s) (x+y) = tilt L r x * tilt L s y := by
  have p : (((r+s:Nat):Int)+(x+y)).toNat = ((r:Int)+x).toNat + ((s:Int)+y).toNat := by omega
  have q : (((r+s:Nat):Int)-(x+y)).toNat = ((r:Int)-x).toNat + ((s:Int)-y).toNat := by omega
  simp only [tilt,p,q,Nat.pow_add]
  ac_rfl

theorem tilt_pos_ratio (L r d : Nat) (hr : d ≤ r) :
    tilt L r d * L^d = base L ^ r * (L+1)^d := by
  simp only [tilt,base,Nat.mul_pow]
  rw [Nat.mul_assoc,← Nat.pow_add,show ((r:Int)-d).toNat + d = r by omega,
    show ((r:Int)+d).toNat = r+d by omega,Nat.pow_add]
  ac_rfl

theorem tilt_neg_ratio (L r d : Nat) (hr : d ≤ r) :
    tilt L r (-(d:Int)) * (L+1)^d = base L ^ r * L^d := by
  simp only [tilt,base,Nat.mul_pow]
  rw [Nat.mul_right_comm,← Nat.pow_add,show ((r:Int)+ -(d:Int)).toNat + d = r by omega,
    show ((r:Int)- -(d:Int)).toNat = r+d by omega,Nat.pow_add]
  ac_rfl

theorem tilt_tangent {L B : Nat} {x : Int} (hb : B < L) (hx : x.natAbs ≤ B) :
    ((L:Int)-x).toNat * tilt L B x ≤ L * base L ^ B := by
  let d := x.natAbs
  have hd : d ≤ B := hx
  by_cases h : 0 ≤ x
  · have he : x = (d:Int) := by unfold d; omega
    rw [he,show ((L:Int)-d).toNat = L-d by omega]
    have u := power_upper L 1 d
    have v := Nat.pow_le_pow_left (Nat.le_succ L) d
    change L^d ≤ (L+1)^d at v
    rw [Nat.mul_one,Nat.succ_mul,Nat.succ_mul] at u
    have small : (L-d)*(L+1)^d ≤ L*L^d := by rw [Nat.sub_mul]; omega
    apply Nat.le_of_mul_le_mul_right (c := L^d) _ (Nat.pow_pos (by omega))
    rw [Nat.mul_assoc,tilt_pos_ratio L B d hd]
    exact Nat.le_trans (Nat.le_of_eq (show _ = (L-d)*(L+1)^d * base L^B by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right _ small) (Nat.le_of_eq (by ac_rfl)))
  · have he : x = -(d:Int) := by unfold d; omega
    rw [he,show ((L:Int)- -(d:Int)).toNat = L+d by omega]
    apply Nat.le_of_mul_le_mul_right (c := (L+1)^d) _ (Nat.pow_pos (Nat.succ_pos _))
    rw [Nat.mul_assoc,tilt_neg_ratio L B d hd]
    exact Nat.le_trans (Nat.le_of_eq (show _ = (L+d)*L^d * base L^B by ac_rfl))
      (Nat.le_trans (Nat.mul_le_mul_right _ (power_lower L d)) (Nat.le_of_eq (by ac_rfl)))

theorem tilt_linear {L B : Nat} {x : Int} (hb : B < L) (hx : x.natAbs ≤ B) :
    (L*L-B*B) * tilt L B x ≤ L * base L ^ B * ((L:Int)+x).toNat := by
  have sq : L*L-B*B ≤ ((L:Int)-x).toNat * ((L:Int)+x).toNat := by
    have aux (d : Nat) (hd : d ≤ B) : L*L-B*B ≤ (L-d)*(L+d) := by
      have iden : (L-d)*(L+d) + d*d = L*L := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d L]
        have := Nat.mul_le_mul hd hd
        have := Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hb)
        omega
      have := Nat.mul_le_mul hd hd
      omega
    by_cases h : 0 ≤ x
    · rw [show ((L:Int)-x).toNat = L-x.natAbs by omega,
        show ((L:Int)+x).toNat = L+x.natAbs by omega]
      exact aux _ hx
    rw [Nat.mul_comm _ ((L:Int)+x).toNat,show ((L:Int)+x).toNat = L-x.natAbs by omega,
      show ((L:Int)-x).toNat = L+x.natAbs by omega]
    exact aux _ hx
  refine Nat.le_trans (Nat.mul_le_mul_right _ sq) ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (tilt_tangent hb hx)

end QueensAzuma

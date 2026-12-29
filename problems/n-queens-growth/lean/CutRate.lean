import CloseCuts

/-!
# From common rational root tests back to logarithmic comparison

The ordinary count uses exponent n whereas the fourth power of the
symmetric count uses 4k. On odd orders this mismatch costs at most
one factor u*n. The close-test gap and this polynomial cost each use
one factor 2^k after squaring the desired inequality.
-/
namespace QueensGrowth

variable {a b u v k n m : Nat}

private theorem price_gap (gap : (u*b)^(8*m) ≤ 2*(a*v)^(8*m)) (k n : Nat) :
    ((u*n)^(k*4) * b^(k*4))^(2*m) ≤ 2^k * ((a*n)^(k*4) * v^(k*4))^(2*m) := by
  have base : (u*n*b)^(8*m) ≤ 2*(a*n*v)^(8*m) := by
    rw [Nat.mul_right_comm u, Nat.mul_right_comm a,Nat.mul_pow (u*b),Nat.mul_pow (a*v),
      ← Nat.mul_assoc 2]
    exact Nat.mul_le_mul_right _ gap
  have e : k*4*(2*m) = 8*m*k := by rw [show (8:Nat) = 4*2 by rfl]; ac_rfl
  rw [← Nat.mul_pow,← Nat.mul_pow (a*n),← Nat.pow_mul (u*n*b),← Nat.pow_mul (a*n*v),
    e,Nat.pow_mul (u*n*b),Nat.pow_mul (a*n*v),← Nat.mul_pow 2]
  exact Nat.pow_le_pow_left base _

private theorem transfer_price {A B U V z x y : Nat} (pb : 0 < B) (pv : 0 < V)
    (gap : (U*B)^(2*m) ≤ 2^k * (A*V)^(2*m)) (extra : z^(2*m) ≤ 2^k)
    (lower : A ≤ B*x) (upper : V*y ≤ U*z) :
    y^m ≤ 2^k * x^m := by
  apply le_pow_cancel (d := 2) (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2*m) (Nat.mul_pos pv pb))
  calc
    _ = (V*y*B)^(2*m) := by
      rw [← Nat.pow_mul y,Nat.mul_comm m 2,← Nat.mul_pow]
      exact congrArg (· ^ (2*m)) (by ac_rfl)
    _ ≤ (U*z*B)^(2*m) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ upper) _
    _ = (U*B)^(2*m) * z^(2*m) := by rw [Nat.mul_right_comm U,Nat.mul_pow]
    _ ≤ 2^k * (A*V)^(2*m) * 2^k := Nat.mul_le_mul gap extra
    _ ≤ 2^k * (B*x*V)^(2*m) * 2^k := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ lower) _))
    _ = _ := by
      rw [show B*x*V = x*(V*B) by ac_rfl,Nat.mul_pow x,Nat.mul_pow (2^k),
        ← Nat.pow_mul x m 2,Nat.mul_comm m 2,Nat.pow_two]
      ac_rfl

variable {c : Int} {L U : Test} {X : Nat → Nat}

/-- Agreement with the ordinary queens count in all positive rational
tests implies log(X(k)^4) − log Q(4k+1−c) = o(k), in integer powers. -/
theorem same_rate_of_tests (hc : c=0 ∨ c=1) (r : RoundedTests L U)
    (nonempty : ∃ a b, L a b) (loc : Located L U) (ord : OrdinaryRoots L U)
    (root : RootTests c X L U) :
    SameRate (fun k => X k ^ 4) (fun k => Q (orderNat k c)) := by
  intro m hm
  obtain ⟨a,b,u,v,lo,hi,gap⟩ := close_tests r nonempty loc ord (8*m) (by omega)
  obtain ⟨ha,hb⟩ := r.lower_pos a b lo
  obtain ⟨hu,hv⟩ := r.upper_pos u v hi
  obtain ⟨J,lowQ⟩ := ord.1 a b lo
  obtain ⟨K,highQ⟩ := ord.2 u v hi
  obtain ⟨R,lowX⟩ := root.1 a b lo
  obtain ⟨S,highX⟩ := root.2 u v hi
  refine ⟨J+K+R+S+b+(10*u*(2*m)+4)*(2*m),?_⟩
  intro k hk
  let n := orderNat k c
  have size : n = 4*k ∨ n = 4*k+1 := by unfold n orderNat; omega
  have pos : 0 < u*n := Nat.mul_pos hu (by omega)
  have extra : (u*n)^(2*m) ≤ 2^k := Root.poly_exp u (by omega) (by omega) (by omega)
  have ql : (a*n)^(k*4) ≤ b^(k*4) * Q n := by
    rw [Nat.pow_mul,Nat.pow_mul]
    exact lower_adjust size hb (Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ ha))
      (lowQ n (by omega))
  have qu : v^(k*4) * Q n ≤ (u*n)^(k*4) * (u*n) := by
    calc
      _ ≤ v^n * Q n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hv (by omega))
      _ ≤ (u*n)^n := highQ n (by omega)
      _ ≤ (u*n)^(k*4+1) := Nat.pow_le_pow_right pos (by omega)
      _ = _ := Nat.pow_succ _ _
  have xl : (a*n)^(k*4) ≤ b^(k*4) * (X k)^4 := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (lowX k (by omega)) _
  have xu : v^(k*4) * (X k)^4 ≤ (u*n)^(k*4) * (u*n) := by
    refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right _ pos)
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (highX k (by omega)) _
  have cmp := price_gap gap k n
  exact ⟨transfer_price (Nat.pow_pos hb) (Nat.pow_pos hv) cmp extra ql xu,
         transfer_price (Nat.pow_pos hb) (Nat.pow_pos hv) cmp extra xl qu⟩

#print axioms same_rate_of_tests
end QueensGrowth

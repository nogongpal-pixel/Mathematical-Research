import Scale

/-! The four survival factors have relative decrements at most 1/a,
where a is the remaining number of edges. The first-order sum
overestimates the true loss by at most 6/a² of the old product. -/
namespace QueensGreedy
open QueensGrowth (steps loss width)

private theorem two_labels {b c u v : Nat} (hu : u ≤ b) (hv : v ≤ c) :
    (b-u)*(c-v) + (u*c+b*v) = b*c + u*v := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hv
  simp only [Nat.add_sub_cancel_left,Nat.add_mul,Nat.mul_add]
  ac_rfl

def linear (a b c u v : Nat) :=
  a*(b*c) + a*(b*c) + a^2*c*u + a^2*b*v

theorem four_decrements {a b c u v : Nat} (ha : 0 < a) (hu : a*u ≤ b) (hv : a*v ≤ c) :
    (a-1)^2 * ((b-u)*(c-v)) + linear a b c u v ≤ a^2*(b*c) + 6*(b*c) := by
  have hu' := Nat.le_trans (Nat.le_mul_of_pos_left _ ha) hu
  have hv' := Nat.le_trans (Nat.le_mul_of_pos_left _ ha) hv
  have t : (a-1)^2 + 2*a = a^2+1 := by
    cases a with
    | zero => omega
    | succ n =>
      rw [Nat.succ_sub_one,Nat.pow_two,Nat.pow_two,Nat.succ_mul n n.succ,Nat.mul_succ n n]
      omega
  have h1 : (a-1)^2*(u*v) ≤ b*c := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le a 1) 2)) ?_
    rw [Nat.pow_two, Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul hu hv
  have h2 : 2*a*(u*c+b*v) ≤ 4*(b*c) := by
    have x := Nat.mul_le_mul_right c hu
    have y := Nat.mul_le_mul_left b hv
    rw [Nat.mul_assoc 2,Nat.mul_add,← Nat.mul_assoc a u c,Nat.mul_left_comm a b v]
    omega
  have lin : linear a b c u v = 2*a*(b*c) + a^2*(u*c+b*v) := by
    unfold linear
    rw [Nat.mul_add, Nat.mul_assoc 2, Nat.two_mul]
    ac_rfl
  rw [lin]
  calc
    _ ≤ (a-1)^2 * ((b-u)*(c-v)) + (2*a*(b*c) + ((a-1)^2+2*a)*(u*c+b*v)) :=
      Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
    _ = (a-1)^2 * ((b-u)*(c-v) + (u*c+b*v)) + 2*a*(b*c) + 2*a*(u*c+b*v) := by
      rw [Nat.add_mul,Nat.mul_add _ ((b-u)*(c-v))]
      ac_rfl
    _ = (a^2+1)*(b*c) + (a-1)^2*(u*v) + 2*a*(u*c+b*v) := by
      rw [two_labels hu' hv',Nat.mul_add,← t,Nat.add_mul]
      ac_rfl
    _ ≤ _ := by rw [Nat.add_mul,Nat.one_mul]; omega

theorem floor_twice {D M : Nat} (pos : 0 < D) (big : D ≤ M) : M ≤ 2 * D * (M / D) := by
  have h := Nat.mod_add_div M D
  have l := Nat.mod_lt M pos
  have m : D ≤ D*(M/D) := Nat.le_mul_of_pos_right _
    ((Nat.le_div_iff_mul_le pos).mpr (by simpa using big))
  rw [Nat.mul_assoc]
  omega

private theorem tail_square {W k a : Nat} (hw : 4 ≤ W) (hk : W^20 ≤ k)
    (ha : k/(W*W) ≤ a) : 24*k*W^12 ≤ a^2 := by
  have hp : 0 < W := by omega
  have bound : W*W ≤ k := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_right hp (by decide)) hk
  have h : k ≤ 2*(W*W)*a := Nat.le_trans (floor_twice (Nat.mul_pos hp hp) bound)
    (Nat.mul_le_mul_left _ ha)
  have big : 96*W^16 ≤ k := by
    have w4 := Nat.pow_le_pow_left hw 4
    calc
      _ ≤ W^4*W^16 := Nat.mul_le_mul_right _ (by omega)
      _ = W^20 := (Nat.pow_add W 4 16).symm
      _ ≤ _ := hk
  apply Nat.le_of_mul_le_mul_left (c := (2*(W*W))^2) _ (Nat.pow_pos (by
    have := Nat.mul_pos hp hp
    omega))
  calc
    _ = 96*W^16*k := by
      rw [show 16=4+12 by decide,Nat.pow_add,show 96=2*2*24 by decide,
        show 4=2+2 by decide,Nat.pow_add,Nat.pow_two,Nat.pow_two]
      ac_rfl
    _ ≤ k*k := Nat.mul_le_mul_right _ big
    _ ≤ _ := by rw [← Nat.pow_two,← Nat.mul_pow]; exact Nat.pow_le_pow_left h 2

private theorem add_errors {M x y a ε δ : Nat} (pos : 0 < x*y)
    (sq : 24*x*y ≤ a) (ep : 16*(x*y)*ε ≤ M) (half : M ≤ 2*(x*y)*δ) :
    6*M + 4*ε*a ≤ δ*a := by
  apply Nat.le_of_mul_le_mul_left (c := 4*(x*y)) _ (Nat.mul_pos (by decide) pos)
  calc
    _ = M * (24*x*y) + (16*(x*y)*ε) * a := by
      rw [Nat.mul_add,show 24=4*6 by decide,show 16=4*4 by decide]
      ac_rfl
    _ ≤ M*a + M*a := Nat.add_le_add (Nat.mul_le_mul_left _ sq) (Nat.mul_le_mul_right _ ep)
    _ = 2*M*a := by rw [Nat.two_mul,Nat.add_mul]
    _ ≤ 2*(2*(x*y)*δ)*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ half)
    _ = _ := by rw [show 4=2*2 by decide]; ac_rfl

theorem aggregate_error {M k i : Nat} (hw : 4 ≤ width k) (hk : (width k)^20 ≤ k)
    (hm : k^2 ≤ M) (hi : i < steps k) :
    6*M + 4*(M/(k*(width k)^14))*(k-i)^2 ≤ M/(k*(width k)^12)*(k-i)^2 := by
  let W := width k
  let a := k-i
  have hp : 0 < W := by unfold W; omega
  have pk : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos hp) hk
  have big : k * W^12 ≤ M := by
    rw [Nat.pow_two] at hm
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_right hp (by decide)) hk)) hm
  have half := floor_twice (Nat.mul_pos pk (Nat.pow_pos hp)) big
  have sq : 24*k*W^12 ≤ a^2 := tail_square hw hk (by
    unfold a W
    unfold steps loss at hi
    omega)
  have ep : 16 * (k * W^12) * (M/(k*W^14)) ≤ M := by
    have w2 := Nat.pow_le_pow_left hw 2
    have scale : 16 * (k * W^12) ≤ k * W^14 := by
      rw [Nat.mul_left_comm,show 14=2+12 by decide,Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w2)
    exact Nat.le_trans (Nat.mul_le_mul_right _ scale) (Nat.mul_div_le _ _)
  exact add_errors (Nat.mul_pos pk (Nat.pow_pos hp)) sq ep half

end QueensGreedy

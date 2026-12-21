import PPCenter
namespace Four.Tower.Centre
open Finset

private lemma oddEven (f : ℕ → ℚ) (m : ℕ) :
    ∏ i ∈ range (2*m), f i = (∏ i ∈ range m, f (2*i+1))*(∏ i ∈ range m, f (2*i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,ih,prod_range_succ,prod_range_succ]
    ring

/-- Split into even and odd denominators and reverse the odd half. -/
theorem E_halves (b : ℚ) (m : ℕ) :
    let n : ℚ := 2*(m:ℚ)+1
    E (b*n) (2*m) = E (b/2*n) m * E (-(b+1)/2*n) m / E (-(1/2:ℚ)*n) m := by
  intro n
  unfold E
  rw [oddEven]
  rw [mul_div_assoc, ← prod_div_distrib]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i hi
    push_cast
    have hi0 : (i:ℚ)+1 ≠ 0 := by positivity
    have hi2 : 2*(i:ℚ)+1+1 ≠ 0 := by positivity
    field_simp; ring
  · rw [← prod_range_reflect (fun i => 1+b*n/(((2*i:ℕ):ℚ)+1))]
    apply prod_congr rfl
    intro i hi
    have hu := mem_range.mp hi
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : i ≤ m-1),
      Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    have hh : (i:ℚ)+1 ≤ m := by exact_mod_cast hu
    have hden : ((((i:ℚ)+1)*2)-n) ≠ 0 := by dsimp [n]; linarith
    have hn2 : 2*((m:ℚ)-1-i)+1 ≠ 0 := by linarith
    have hi0 : (i:ℚ)+1 ≠ 0 := by positivity
    have hd : 1 + -(1/2:ℚ)*n/((i:ℚ)+1) ≠ 0 := by
      intro hz
      field_simp [hi0] at hz
      apply hden; linear_combination hz
    apply (eq_div_iff hd).mpr
    field_simp [hi0,hn2]
    dsimp [n]
    ring

theorem signed_half (m : ℕ) :
    E (-(1/2:ℚ)*(2*(m:ℚ)+1)) m * fac m = (-1:ℚ)^m*halfPoch m := by
  rw [mul_comm, ← rise_factor]
  have he := half_rise 0 m
  simp only [zero_add,Nat.cast_zero,half_zero,one_mul] at he
  rw [he]
  unfold rising
  rw [← prod_range_reflect (fun i => -(1/2:ℚ)*(2*(m:ℚ)+1)+1+(i:ℚ))]
  rw [show (-1:ℚ)^m = ∏ _i ∈ range m, (-1:ℚ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
  unfold h
  push_cast
  ring

theorem E_power (m : ℕ) :
    let n : ℚ := 2*(m:ℚ)+1
    E (-n) m / E (-(1/2:ℚ)*n) m = 4^m := by
  intro n
  have h1 := Eneg m
  have h2 := signed_half m
  have hd := duplicate m
  have hm : fac m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : halfPoch m ≠ 0 := by
    intro h0; rw [h0,mul_zero] at hd; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) hd
  have hz : E (-(1/2:ℚ)*n) m ≠ 0 := by
    intro he
    change E (-(1/2:ℚ)*n) m*fac m=_ at h2
    rw [he,zero_mul] at h2
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) hP) h2.symm
  apply (div_eq_iff hz).mpr
  apply mul_right_cancel₀ (pow_ne_zero 2 hm)
  change fac (2*m) = _ at hd
  rw [hd] at h1
  change E (-n) m * fac m^2 = _ at h1
  change E (-(1/2:ℚ)*n) m * fac m = _ at h2
  linear_combination (norm := ring_nf) h1 - 4^m*fac m*h2

theorem E_prime_halves {p : ℕ} (ho : Odd p) (b:ℚ) :
    E (b*p) (p-1) =
      E (b/2*p) (p/2) * E (-(b+1)/2*p) (p/2) / E (-(1/2:ℚ)*p) (p/2) := by
  have hn : 2*(p/2)+1=p := by have := Nat.odd_iff.mp ho; omega
  have hq : 2*((p/2:ℕ):ℚ)+1=p := by exact_mod_cast hn
  simpa only [show 2*(p/2)=p-1 by omega,hq] using E_halves b (p/2)

theorem E_prime_power {p : ℕ} (ho : Odd p) :
    (4:ℚ)^(p-1) = (E (-(p:ℚ)) (p/2) / E (-(1/2:ℚ)*p) (p/2))^2 := by
  have hn : 2*(p/2)+1=p := by have := Nat.odd_iff.mp ho; omega
  have hq : 2*((p/2:ℕ):ℚ)+1=p := by exact_mod_cast hn
  have e := E_power (p/2)
  dsimp only at e
  rw [hq] at e
  rw [e, ←pow_mul]; congr 1; omega
end Four.Tower.Centre

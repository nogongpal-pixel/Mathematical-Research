import PPCenter
namespace Four.Tower.Centre
noncomputable section

private lemma fac_ne (m : ℕ) : fac m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private lemma half_ne (m : ℕ) : halfPoch m ≠ 0 := by
  intro hz
  have e := duplicate m
  rw [hz,mul_zero] at e
  exact fac_ne _ e

private lemma half_long (m : ℕ) :
    let n := 2*m+1
    halfPoch (n+m) = halfPoch m * ((n:ℚ)/2 * fac (2*m) * E ((n:ℚ)/2) (2*m)) := by
  intro n
  have hn : (n:ℚ) = 2*(m:ℚ)+1 := by simp [n]
  rw [Nat.add_comm, half_rise, show (m:ℚ)+h=(n:ℚ)/2 by rw [hn]; unfold h; ring,
    show n=2*m+1 by rfl,rise_first]

lemma center9 (m : ℕ) :
    let n := 2*m+1
    X K₀ n (m+1) / (n:ℚ)^2 =
      3*(1/1024:ℚ)^(2*m) * (E n (2*m))^3 * E ((n:ℚ)/2) (2*m) * E (3*(n:ℚ)/2) (2*m) := by
  intro n
  have hn : (n:ℚ) = 2*(m:ℚ)+1 := by simp [n]
  have hn0 : (n:ℚ) ≠ 0 := by rw [hn]; positivity
  have hfac := fac_ne m
  have hhalf := half_ne m
  have am : a n = 2*(1/4:ℚ)^n * E n (2*m) := by simpa [n] using amain (2*m)
  have hp : halfPoch (n+m+n) = (halfPoch m * ((n:ℚ)/2 * fac (2*m) * E ((n:ℚ)/2) (2*m))) *
        (3*(n:ℚ)/2 * fac (2*m) * E (3*(n:ℚ)/2) (2*m)) := by
    rw [half_rise, half_long m, show ((n+m:ℕ):ℚ)+h=3*(n:ℚ)/2 by push_cast; rw [hn]; unfold h; ring,
      show n=2*m+1 by rfl,rise_first]
  let z := (1/4:ℚ)^(2*m)
  have hz : z ≠ 0 := pow_ne_zero _ (by norm_num)
  have ten : (1/1024:ℚ)^(2*m) = z^5 := by
    change _=((1/4:ℚ)^(2*m))^5
    rw [← pow_mul, Nat.mul_comm (2*m) 5, pow_mul (1/4:ℚ)]; norm_num
  have six : (1/64:ℚ)^n = (z/4)^3 := by
    rw [show (1/64:ℚ)=(1/4)^3 by norm_num, ← pow_mul, Nat.mul_comm 3 n,pow_mul,
      show n=2*m+1 by rfl, pow_succ (1/4:ℚ) (2*m)]; dsimp [z]; ring
  have four : (1/4:ℚ)^n = z/4 := by rw [show n=2*m+1 by rfl,pow_succ]; dsimp [z]; ring
  have d := duplicate m
  have dz : z * (fac (2*m))^2 = (fac m)^2 * (halfPoch m)^2 := by
    dsimp [z]; rw [one_div,inv_pow]
    change (4^(2*m):ℚ)⁻¹ * ((2*m).factorial:ℚ)^2 = _
    rw [d, Nat.mul_comm 2 m, pow_mul]
    field_simp [fac]
  rw [X,K₀,if_pos (by dsimp [n];omega),show 2*n+(m+1)=(n+m+n)+1 by omega,
    show prevHalf ((n+m+n)+1) = halfPoch (n+m+n) by simp only [prevHalf,halfPoch,Nat.cast_add],
    hp,show n-(m+1)=m by dsimp [n];omega, invHalf,half_step,show (m:ℚ)+h=(n:ℚ)/2 by rw [hn]; unfold h; ring,
    scale, am, invFac,ten,six,four]
  field_simp [hn0,hfac,hhalf]
  linear_combination (norm := ring_nf) (4096 * E n (2*m)^3 * E ((n:ℚ)/2) (2*m) * E (3*(n:ℚ)/2) (2*m)) * dz

lemma center8 (m : ℕ) :
    let n := 2*m+1
    4 * (X D₀ n m / (n:ℚ)^2) =
      (1/65536:ℚ)^(2*m) * E n (2*m)^3 * E ((n:ℚ)/2) (2*m) *
        (E (-(n:ℚ)) m)^3 / (E n m)^2 := by
  intro n
  have hn : (n:ℚ) = 2*(m:ℚ)+1 := by simp [n]
  have hn0 : (n:ℚ) ≠ 0 := by rw [hn]; positivity
  have hfac := fac_ne m
  have hfac' := fac_ne (2*m)
  have hfac'' := fac_ne (n+m)
  have am : a n = 2*(1/4:ℚ)^n * E n (2*m) := by simpa [n] using amain (2*m)
  let z := (1/4:ℚ)^(2*m)
  have hz : z ≠ 0 := pow_ne_zero _ (by norm_num)
  have ten : (1/65536:ℚ)^(2*m) = z^8 := by
    change _=((1/4:ℚ)^(2*m))^8
    rw [← pow_mul, Nat.mul_comm (2*m) 8, pow_mul (1/4:ℚ)]; norm_num
  have four : (1/4:ℚ)^n = z/4 := by
    rw [show n=2*m+1 by rfl,pow_succ]; dsimp [z]; ring
  have six : (1/64:ℚ)^n = (z/4)^3 := by
    rw [show (1/64:ℚ)=(1/4)^3 by norm_num, ← pow_mul, Nat.mul_comm 3 n,pow_mul,four]
  have d := duplicate m
  have dz : z * (fac (2*m))^2 = (fac m)^2 * (halfPoch m)^2 := by
    dsimp [z]; rw [one_div,inv_pow]
    change (4^(2*m):ℚ)⁻¹ * ((2*m).factorial:ℚ)^2 = _
    rw [d, Nat.mul_comm 2 m, pow_mul]
    field_simp [fac]
  have fd := Eneg m
  rw [← hn] at fd
  have em : E (-(n:ℚ)) m = (-1:ℚ)^m * fac (2*m) / fac m^2 :=
    (eq_div_iff (pow_ne_zero _ hfac)).mpr fd
  have ep' := fac_rise n m
  rw [rise_factor] at ep'
  have nf : fac n = (n:ℚ) * fac (2*m) := by simp [n,fac,Nat.factorial_succ]
  rw [nf] at ep'
  have ep : E n m = fac (n+m)/ ((n:ℚ)*fac (2*m)*fac m) := by
    apply (eq_div_iff (mul_ne_zero (mul_ne_zero hn0 hfac') hfac)).mpr
    linear_combination -ep'
  have esign : ((-1:ℚ)^m)^3 = (-1:ℚ)^m := by
    rw [← pow_mul, Nat.mul_comm m 3,pow_mul]; norm_num
  rw [X,D₀,show 2*n-m=(n+m)+1 by dsimp [n];omega,
    show prevHalf ((n+m)+1) = halfPoch (n+m) by simp only [prevHalf,halfPoch,Nat.cast_add],
    half_long m,scale,am,invFac,ten,six,four,em,ep]
  simp only [div_pow,mul_pow,esign]
  rw [show 2*m+1=n by rfl]

  field_simp [hn0,hfac,hfac',hfac'']
  have sqr := congrArg (fun t:ℚ => t^2) dz
  linear_combination (norm := ring_nf) - (1024 * E n (2*m)^3 * E ((n:ℚ)/2) (2*m)) * sqr

end
end Four.Tower.Centre

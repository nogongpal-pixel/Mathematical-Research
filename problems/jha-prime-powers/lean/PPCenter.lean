import Four.TowerExtra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Four.Tower.Centre
noncomputable section
open Finset

/-- Product of the first k rising factors with initial value x. -/
def rising (x : ℚ) (k : ℕ) : ℚ := ∏ i ∈ range k, (x+i)

/-- The first k factors of the scaled factorial product centred at x. -/
def E (x : ℚ) (k : ℕ) : ℚ := ∏ i ∈ range k, (1+x/((i:ℚ)+1))

abbrev fac (k : ℕ) : ℚ := k.factorial

lemma rising_succ (x : ℚ) (k : ℕ) : rising x (k+1) = rising x k * (x+k) := by
  exact prod_range_succ _ _
lemma E_succ (x : ℚ) (k : ℕ) : E x (k+1) = E x k * (1+x/((k:ℚ)+1)) := by
  exact prod_range_succ _ _

lemma rise_add (x : ℚ) (k l : ℕ) :
    rising x (k+l) = rising x k * rising (x+k) l := by
  induction l with
  | zero => simp [rising]
  | succ l ih =>
    rw [← Nat.add_assoc, rising_succ, ih, rising_succ, Nat.cast_add]; ring

lemma half_rise (k l : ℕ) :
    halfPoch (k+l) = halfPoch k * rising (k+h) l := by
  induction l with
  | zero => simp [rising]
  | succ l ih =>
    rw [← Nat.add_assoc, half_step, rising_succ, ih, Nat.cast_add]; ring

lemma rise_factor (x : ℚ) (k : ℕ) :
    rising (x+1) k = fac k * E x k := by
  induction k with
  | zero => simp [rising, E, fac]
  | succ k ih =>
    rw [rising_succ, E_succ, ih]
    simp only [fac, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h : (k:ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

lemma fac_rise (n k : ℕ) : fac (n+k) = fac n * rising ((n:ℚ)+1) k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    change fac ((n+k)+1) = _
    rw [show fac ((n+k)+1) = ((n:ℚ)+k+1)*fac (n+k) by simp [fac, Nat.factorial_succ],
      ih, rising_succ]
    ring

lemma rise_first (x : ℚ) (k : ℕ) : rising x (k+1) = x * fac k * E x k := by
  rw [show k+1=1+k by omega, rise_add, Nat.cast_one, rise_factor]; simp [rising,mul_assoc]

lemma amain (k : ℕ) :
    a (k+1) = 2 * (1/4:ℚ)^(k+1) * E (k+1) k := by
  let n := k+1
  have u := fac_rise n n
  rw [show n+n=2*n by omega, rise_factor, E_succ] at u
  have v := duplicate n
  change fac (2*n) = 4^n*fac n*halfPoch n at v
  have hf : fac n ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (k:ℚ)+1 ≠ 0 := by positivity
  change a n = 2*(1/4:ℚ)^n*E (k+1) k
  rw [a,invFac, ← div_eq_mul_inv]
  change halfPoch n / fac n = _
  rw [one_div, inv_pow]
  have hx : (n:ℚ)=(k:ℚ)+1 := Nat.cast_succ _
  rw [hx, div_self hn] at u
  field_simp
  apply mul_left_cancel₀ hf
  linear_combination (norm := ring_nf) u - v

lemma Eneg (m : ℕ) :
    E (-(2*(m:ℚ)+1)) m * (fac m)^2 = (-1:ℚ)^m * fac (2*m) := by
  have e := rise_factor (-(2*(m:ℚ)+1)) m
  have f := fac_rise m m
  have eq : rising (-(2*(m:ℚ)+1)+1) m = (-1:ℚ)^m * rising ((m:ℚ)+1) m := by
    rw [rising, ← prod_range_reflect (fun i => -(2*(m:ℚ)+1)+1+(i:ℚ))]
    unfold rising
    rw [show (-1:ℚ)^m=∏ _i ∈ range m, (-1:ℚ) by simp, ← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hil := mem_range.mp hi
    rw [Nat.cast_sub (by omega : i ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
    ring
  rw [e] at eq
  rw [show 2*m=m+m by omega, f]
  linear_combination (fac m)*eq

lemma center7 (m : ℕ) :
    let n := 2*m+1
    V L₀ n (m+1) / (n:ℚ)^2 =
       (1/256:ℚ)^(2*m) * (E n (2*m))^3 * E ((n:ℚ)/2) (2*m) * E (-(n:ℚ)) m := by
  intro n
  have hn : (n:ℚ) = 2*(m:ℚ)+1 := by simp [n]
  have hp : halfPoch (n+m) = halfPoch m * ((n:ℚ)/2 * fac (2*m) * E ((n:ℚ)/2) (2*m)) := by
    rw [Nat.add_comm, half_rise, show (m:ℚ)+h=(n:ℚ)/2 by rw [hn]; unfold h; ring, show n=2*m+1 by rfl,rise_first]
  have hs : (-1:ℚ)^(n+(m+1))=(-1:ℚ)^m := by
    rw [show n+(m+1)=m+2*(m+1) by dsimp [n]; omega, pow_add, pow_mul]; norm_num
  have hhalf : halfPoch m ≠ 0 := by
    have dup := duplicate m
    intro hz
    rw [hz,mul_zero] at dup
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (fac (2*m)) ≠ 0) dup
  have hfac : fac m ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hn0 : (n:ℚ) ≠ 0 := by rw [hn]; positivity
  have fd := Eneg m
  rw [← hn] at fd
  have s2 : (-1:ℚ)^m * fac (2*m) = E (-(n:ℚ)) m * fac m ^ 2 := fd.symm
  have am : a n = 2*(1/4:ℚ)^n * E n (2*m) := by simpa [n] using amain (2*m)
  rw [V,L₀,if_pos (by dsimp [n]; omega),hs,show n+(m+1)=(n+m)+1 by omega,
    show prevHalf ((n+m)+1) = halfPoch (n+m) by simp only [prevHalf,halfPoch,Nat.cast_add],
    hp,show n-(m+1)=m by dsimp [n]; omega,invHalf,half_step,show (m:ℚ)+h=(n:ℚ)/2 by rw [hn]; unfold h; ring,
    scale, am, invFac]
  change _ * _ * _ / _ = _
  have hpwr : (1/256:ℚ)^(2*m) = 256*((1/4:ℚ)^n)^4 := by
    rw [show n=2*m+1 by rfl, pow_succ (1/4:ℚ) (2*m), mul_pow, ← pow_mul, Nat.mul_comm (2*m) 4,pow_mul (1/4:ℚ)]
    norm_num
    ring
  rw [hpwr]
  change _ = 256*((1/4:ℚ)^n)^4*E _ _ ^ 3*E _ _*E _ _
  field_simp [hhalf,hfac,hn0]
  linear_combination (norm := ring_nf) (256 * E n (2*m)^3 * E ((n:ℚ)/2) (2*m)) * s2

end
end Four.Tower.Centre

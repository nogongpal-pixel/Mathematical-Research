import DK.Semi

/-! The middle products. A two-term recurrence leaves a single exceptional step. -/
noncomputable section
namespace DK
open Finset

private theorem middle_step_alg (p d e : R) (a r : ℕ) (hr : 2 ≤ r) :
    p * (1 - q^(a+r)) * (d * geom r) * e =
    p * (1 - q^a) * (d * geom r) * e + q^a * (p*d*e) := by
    rw [pow_add]
    conv_rhs => rhs; rw [← mul_one (p*d*e), ← geom_cancel (show 0 < r by omega)]
    ring

private theorem mminusBack (a r : ℕ) (hr : 0 < r) :
    minus a r = minus a (r-1) * (1-q^(a+(r-1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact prod_range_succ (fun i => (1-q^(a+i))) k

private theorem mminusFront (a r : ℕ) (hr : 0 < r) :
    minus a r = minus (a+1) (r-1) * (1-q^a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simpa only [minus, Nat.succ_sub_one, Nat.add_zero, Nat.add_assoc,
    Nat.add_comm 1] using prod_range_succ' (fun i => (1-q^(a+i) : R)) k

private theorem mrecipBack (r : ℕ) (hr : 2 ≤ r) :
    recip 2 (r-1) = recip 2 (r-1-1) * geom r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa only [recip, show 2+k-1 = k+1 by omega, Nat.add_sub_cancel] using
    prod_range_succ (fun i => geom (2+i)) k

private theorem middle_step {m N r : ℕ} (hr : 2 ≤ r) (hN : m+r ≤ N) :
    B m r (N+1) = B m r N + q^(N+1-r) * B m (r-1) N := by
  unfold B
  rw [mminusBack (N+1+1-r) r (by omega), mminusFront (N+1-r) r (by omega), mrecipBack r hr]
  rw [show N+1+1-r = N+1-r+1 by omega, show N+1-(r-1) = N+1-r+1 by omega,
    show N+1-r+1+(r-1) = (N+1-r)+r by omega]
  exact middle_step_alg _ _ _ _ _ hr

private theorem mrecipFront (a r : ℕ) (hr : 0 < r) :
    recip a r = recip (a+1) (r-1) * geom a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simpa only [recip, Nat.succ_sub_one, Nat.add_zero, Nat.add_assoc,
    Nat.add_comm 1] using prod_range_succ' (fun i => geom (a+i)) k

private theorem mDouble (a : ℕ) (ha : 0 < a) :
    (1-q^(a+a)) * geom a = 1+q^a := by
  rw [pow_add, show 1-q^a*q^a = (1+q^a)*(1-q^a) by ring, mul_assoc, geom_cancel ha, mul_one]

private theorem mExcEq {m : ℕ} (hm : 2 ≤ m) :
    B m 2 (2*m+2) = (1+q^(m+1)) * (1-q^(2*m+1)) * geom 2 * recip (m+2) (m-1) := by
  rw [B, show 2*m+2+1-2 = 2*m+1 by omega, mrecipFront (m+1) m (by omega)]
  simp only [minus, prod_range_succ, prod_range_zero, Nat.add_zero, one_mul, show 2-1 = 1 by rfl]
  rw [show recip 2 1 = geom 2 by simp [recip], show 2*m+1+1 = m+1+(m+1) by omega,
    ← mDouble (m+1) (by omega)]
  ring

private theorem middle_two : Pos (B 2 2 6) := by
  rw [show 6 = 2*2+2 by rfl, mExcEq (m:=2) le_rfl]
  change Pos ((1+q^3) * (1-q^5) * geom 2 * recip 4 1)
  rw [show recip 4 1 = geom 4 by simp [recip],
    show (1+q^3)*(1-q^5) = (1-q^(4+4)) + q^3 * (1-q^2) by ring]
  rw [add_mul, add_mul, mul_right_comm (1-q^(4+4)), mDouble 4 (by omega),
    mul_assoc (q^3), geom_cancel (show 0 < 2 by omega), mul_one]
  exact ((pos_one.add (pos_pow 4)).mul (pos_geom (by omega))).add
    ((pos_pow 3).mul (pos_geom (by omega)))

private theorem middle_exception {m : ℕ} (hm : 2 ≤ m) :
    Pos (B m 2 (2*m+2)) := by
  rcases hm.eq_or_lt with rfl|hbig
  · exact middle_two
  rw [mExcEq hm, mul_assoc, mul_assoc]
  apply (pos_one.add (pos_pow _)).mul
  rw [show 1-q^(2*m+1) = (1-q^(2*m-1)) + q^(2*m-1)*(1-q^2) by
    rw [show 2*m+1 = 2*m-1+2 by omega, pow_add]; ring]
  rw [← mul_assoc, add_mul, add_mul, mul_right_comm (1-q^(2*m-1)),
    mul_assoc (q^(2*m-1)), geom_cancel (show 0 < 2 by omega), mul_one]
  exact ((pos_chop (by omega) (by omega) (by omega)).mul (pos_geom (by omega))).add
    ((pos_pow _).mul (pos_recip (by omega) _))

private theorem mrecipSplit (a l i j : ℕ) (h : l = i+j) :
    recip a l = recip a i * recip (a+i) j := by
  simp only [h, recip, prod_range_add, Nat.add_assoc]

private theorem mminusSplit (a l i j : ℕ) (h : l = i+j) :
    minus a l = minus a i * minus (a+i) j := by
  simp only [h, minus, prod_range_add, Nat.add_assoc]

private theorem middle_init {m r : ℕ} (h : r ≤ m) :
    Pos (B m r (m+r)) := by
  rw [B, show m+r+1-r = m+1 by omega, mrecipSplit (m+1) m r (m-r) (by omega)]
  rw [← mul_assoc, mul_right_comm (minus (m+1) r), minus_cancel (by omega), one_mul]
  exact (pos_recip (by omega) _).mul (pos_recip (by omega) _)

private theorem middle_low {m N : ℕ} (hN : m+1 ≤ N) (hle : N ≤ 2*m) :
    Pos (B m m N) := by
  rw [B, mminusSplit (N+1-m) m (2*m-N) (N-m) (by omega),
    mrecipSplit 2 (m-1) (N-m-1) (2*m-N) (by omega),
    mrecipSplit (m+1) m (N-m) (2*m-N) (by omega)]
  rw [show N+1-m+(2*m-N) = m+1 by omega, show 2+(N-m-1) = N+1-m by omega]
  rw [mul_comm (recip 2 _), mul_mul_mul_comm (minus _ _), minus_cancel (by omega), one_mul]
  rw [mul_mul_mul_comm, minus_cancel (by omega), one_mul]
  exact (pos_recip (by omega) _).mul (pos_recip (by omega) _)


private theorem middle_high {m N r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : r ≤ m) (hN : m+r ≤ N) : Pos (B m r N) := by
  induction N generalizing r with
  | zero => omega
  | succ N ih =>
    rcases (Nat.eq_or_lt_of_le hN) with hbase|hmore
    · exact hbase ▸ middle_init h
    by_cases hbad : r = 2 ∧ N = 2*m+1
    · exact (hbad.1.symm ▸ hbad.2.symm ▸ middle_exception hm : Pos (B m r (N+1)))
    rw [middle_step hr (by omega)]
    refine (ih hr h (by omega)).add ((pos_pow _).mul ?_)
    by_cases htwo : r = 2
    · exact (show r-1 = 1 by omega).symm ▸ pos_B_one hm (by omega) (by omega)
    · exact ih (by omega) (by omega) (by omega)

theorem pos_B {m N : ℕ} (hm : 2 ≤ m) (hN : m+1 ≤ N) : Pos (B m m N) := by
  by_cases hle : N ≤ 2*m
  · exact middle_low hN hle
  · exact middle_high hm hm le_rfl (by omega)

end DK

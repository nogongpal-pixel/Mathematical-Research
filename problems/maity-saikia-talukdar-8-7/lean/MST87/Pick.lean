import MST87.Stretch
namespace MST87
noncomputable section
open PowerSeries Finset

def pick (m i : ℕ) (a : PS) : PS := mk fun n => coeff (m*n+i) a

@[simp] theorem coeff_pick (m i : ℕ) (a : PS) (n : ℕ) :
    coeff n (pick m i a) = coeff (m*n+i) a := coeff_mk _ _

private theorem scaled_sum {m i : ℕ} (hm : 0 < m) (hi : i < m) (n : ℕ)
    (f : ℕ → ℤ) (hf : ∀ k, ¬m ∣ k → f k = 0) :
    ∑ k ∈ range (m*n+i+1), f k = ∑ k ∈ range (n+1), f (m*k) := by
  rw [← sum_image (f := f) (g := (m * ·)) (s := range (n+1))
      (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hm h)]
  refine (sum_subset ?_ ?_).symm
  · rintro y hy
    exact (mem_image.mp hy).elim fun k hk => mem_range.mpr
      (lt_of_eq_of_lt hk.2.symm (Nat.lt_succ_of_le
        ((Nat.mul_le_mul_left m (Nat.le_of_lt_succ (mem_range.mp hk.1))).trans
          (Nat.le_add_right _ _))))
  · exact fun x hx hx' => hf x fun ⟨k, hk⟩ => hx' (mem_image.mpr ⟨k, mem_range.mpr
      ((Nat.mul_lt_mul_left hm).mp (by
        have h := mem_range.mp hx
        rw [Nat.mul_succ]
        omega)), hk.symm⟩)

theorem pick_mul (m i : ℕ) (hm : 0<m) (hi : i<m) (a b : PS) :
    pick m i (stretch m hm a * b) = a * pick m i b := by
  ext n
  rw [coeff_pick, coeff_mul, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    scaled_sum hm hi n _ (fun k h => by simp [coeff_stretch, h])]
  exact sum_congr rfl fun k hk => by
    simp [coeff_stretch, Nat.mul_div_cancel_left _ hm, Nat.mul_sub,
      Nat.add_sub_assoc (Nat.mul_le_mul_left m (Nat.le_of_lt_succ (mem_range.mp hk))) i,
      Nat.add_comm (m*n) i, Nat.add_comm i (m*n-m*k)]

theorem pick_add (m i : ℕ) (a b : PS) :
    pick m i (a+b) = pick m i a + pick m i b :=
  PowerSeries.ext fun _ => by simp

theorem pick_sub (m i : ℕ) (a b : PS) :
    pick m i (a-b) = pick m i a - pick m i b :=
  PowerSeries.ext fun _ => by simp

theorem pick_const_mul (m i : ℕ) (a : PS) (n : ℕ) :
    pick m i ((n:PS)*a) = (n:PS)*pick m i a :=
  PowerSeries.ext fun k => by
    rw [coeff_pick, ← map_natCast (PowerSeries.C (R:=ℤ)), coeff_C_mul, coeff_C_mul, coeff_pick]

theorem pick_only (m i j : ℕ) (hm : 0<m) (hi : i<m) (hj : j<m) (a : PS) :
    pick m i (X^j * stretch m hm a) = if i=j then a else 0 := by
  ext n
  rw [coeff_pick, coeff_X_pow_mul', coeff_stretch]
  split_ifs with hj' hd he he he <;> try simp_all [Nat.mul_div_cancel_left _ hm]
  exact False.elim (he (hd.elim fun k hk => by
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
      using congrArg (· % m) (show m*n+i = m*k+j by omega)))
end
end MST87

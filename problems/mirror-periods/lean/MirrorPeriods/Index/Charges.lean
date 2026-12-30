module

public import MirrorPeriods.Index.Loop
public import MirrorPeriods.Index.Counterexamples

/-!
# The exact common denominator of the transposed loop
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- The charges around the transposed loop, repeating the first charge at the end. -/
def charges : List ℤ → ℚ → List ℚ
  | [], q => [q]
  | b::a, q => F (b::a) q :: charges a q

def Clears (k : ℤ) (a : List ℚ) : Prop :=
  ∀ q ∈ a, ∃ m : ℤ, (k:ℚ) * q = m

theorem mem_F (a : List ℤ) (q : ℚ) : F a q ∈ charges a q := by
  cases a <;> simp [charges, F]

theorem clears_iff (a : List ℤ) (q : ℚ) (k : ℤ) :
    Clears k (charges a q) ↔ ∃ m : ℤ, (k:ℚ)*q = m := by
  induction a with
  | nil => simp [Clears, charges]
  | cons b a ih =>
    rw [charges, ← ih]
    simp only [Clears, List.forall_mem_cons]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨m, hm⟩ := h _ (mem_F a q)
    refine ⟨k-b*m, ?_⟩
    rw [F, Int.cast_sub, Int.cast_mul]
    linear_combination -(b:ℚ)*hm

theorem clear_fraction (k a d : ℤ) (hd : (d:ℚ) ≠ 0) :
    (∃ m : ℤ, (k:ℚ) * (a / (d:ℚ)) = m) ↔ d ∣ k*a := by
  simp only [← mul_div_assoc, div_eq_iff hd, ← Int.cast_mul, Int.cast_inj]
  simp only [dvd_def, mul_comm d]

theorem loop_order {n : ℕ} (hn : 2 ≤ n) (q : ℚ) (hq : F (loop n) q = q) (k : ℤ) :
    Clears k (charges (loop n) q) ↔ multiplier n * index n ∣ k := by
  have hd : (((multiplier n * mPrime n:ℤ):ℚ)) ≠ 0 := by
    rw [Int.cast_mul]
    exact denominator_ne hn
  rw [clears_iff, (loop_iff hn _).mp hq, root, ← Int.cast_mul,
    clear_fraction _ _ _ hd, character_order hn]

def mirrorCharges (n : ℕ) :=
  if n%2 = 1 then charges (loop n) (root n) else (1/2 : ℚ) :: charges (loop n) (root n)

theorem mirror_order {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    Clears k (mirrorCharges n) ↔ multiplier n * index n ∣ k := by
  have h := loop_order hn (root n) ((loop_iff hn _).mpr rfl) k
  rw [mirrorCharges]
  split
  · exact h
  rename_i he
  rw [← h]
  simp only [Clears, List.forall_mem_cons]
  refine ⟨And.right, fun hu => ⟨?_, hu⟩⟩
  have hd : (2:ℤ) ∣ k := by
    have hm := dvd_of_mul_right_dvd (h.mp hu)
    rw [multiplier, row, ite_eq_right he] at hm
    exact hm
  simpa using (clear_fraction k 1 2 (by simp)).mpr (by simpa using hd)

/-- Annihilator after raising the full character to the power 1 (odd) or 2 (even). -/
theorem quotient_order {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    Clears (multiplier n * k) (mirrorCharges n) ↔ index n ∣ k := by
  rw [mirror_order hn, Int.mul_dvd_mul_iff_left (multiplier_pos n).ne']

theorem loss {n p : ℕ} (hn : 2 ≤ n) (hp : 1 < p) (h : p ∣ defect n) :
    index n < mPrime n ∧ (p:ℤ) * index n ≤ mPrime n := by
  refine ⟨index_smaller hn (fun he => ?_), ?_⟩
  · exact hp.not_ge (Nat.le_of_dvd Nat.one_pos (he ▸ h))
  have hg : 0 < defect n := Int.gcd_pos_of_ne_zero_left _ (defect_bound n hn).1.ne'
  rw [← index_mul, mul_comm (index n)]
  exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_of_dvd hg h)) (index_pos hn).le

theorem four_losses :
    53 * index 159 ≤ mPrime 159 ∧ 499 * index 254 ≤ mPrime 254 ∧
    151 * index 764 ≤ mPrime 764 ∧ 523 * index 892 ≤ mPrime 892 := by
  exact ⟨(loss (by decide) (by decide) factor_159).2,
    (loss (by decide) (by decide) factor_254).2,
    (loss (by decide) (by decide) factor_764).2,
    (loss (by decide) (by decide) factor_892).2⟩

end MirrorPeriods.Index

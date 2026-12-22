import Base

/-!
A uniform bound for a sum of samples on a single arithmetic progression.
Replace each block of length D by the first or next sample.
-/

noncomputable section
open Finset
namespace Hook

private theorem sample_block {f : ℕ → ℝ} (hf : Antitone f) (b D : ℕ) :
    (D : ℝ) * f (b+D) ≤ ∑ j ∈ range D, f (b+j) ∧
    ∑ j ∈ range D, f (b+j) ≤ (D : ℝ) * f b := by
  constructor
  · calc
      _ = ∑ _ ∈ range D, f (b+D) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j hj => hf (Nat.add_le_add_left (mem_range.mp hj).le b)
  · calc
      _ ≤ ∑ _ ∈ range D, f b := sum_le_sum fun j _ => hf (Nat.le_add_right b j)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem sample_bounds {f : ℕ → ℝ} (hf : Antitone f) (hn : ∀ j, 0 ≤ f j)
    (b D N : ℕ) :
    (D:ℝ) * ((∑ i ∈ range N, f (b+D*i)) - f b + f (b+D*N))
        ≤ ∑ j ∈ range (b+D*N), f j ∧
    (∑ j ∈ range (b+D*N), f j)
        ≤ (b:ℝ) * f 0 + (D:ℝ) * (∑ i ∈ range N, f (b+D*i)) := by
  induction N with
  | zero =>
    simp only [range_zero, sum_empty, zero_sub, neg_add_cancel,
      mul_zero, add_zero]
    exact ⟨sum_nonneg fun j _ => hn j, by simpa using (sample_block hf 0 b).2⟩
  | succ N ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, sum_range_add f, sum_range_succ]
    obtain ⟨hlo, hhi⟩ := sample_block hf (b+D*N) D
    constructor
    · linarith only [ih.1, hlo]
    · linarith only [ih.2, hhi]

private theorem reverse_sum {p : ℤ → ℝ} (hp : valid p)
    (n J : ℕ) (hJ : n + 1 ≤ J) :
    ∑ j ∈ range J, p ((n : ℤ) - j) = partSum p n := by
  calc
    _ = ∑ j ∈ range (n+1), p ((n : ℤ) - j) := by
      symm
      apply sum_subset (range_mono hJ)
      intro j _ hj
      rw [mem_range] at hj
      exact hp.2.1 _ (by omega)
    _ = ∑ j ∈ range (n+1), p (((n+1-1-j : ℕ) : ℤ)) := by
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      congr 1
      omega
    _ = partSum p n := sum_range_reflect (fun x : ℕ => p x) (n+1)

theorem progression {p : ℤ → ℝ} (hp : valid p) (b D : ℕ) (hD : 0 < D) :
    Mean p (fun n => ∑ i ∈ range (n+1), p ((n:ℤ) - ↑(b + D*i))) (1 / (D:ℝ)) := by
  refine ⟨((b:ℝ) + D) / D, ?_⟩
  intro n
  let f := fun j : ℕ => p ((n:ℤ) - j)
  have hf : Antitone f := fun i j hij => hp.1 (by omega)
  have hn : ∀ j, 0 ≤ f j := fun _ => hp.2.2 _
  obtain ⟨hlo, hhi⟩ := sample_bounds hf hn b D (n+1)
  have he : (∑ j ∈ range (b+D*(n+1)), f j) = partSum p n :=
    reverse_sum hp n _ ((Nat.le_mul_of_pos_left (n+1) hD).trans (Nat.le_add_left _ _))
  rw [he] at hlo hhi
  have hzero : f 0 = p n := by simp [f]
  rw [hzero] at hhi
  have hfb : f b ≤ p n := hzero ▸ hf (Nat.zero_le b)
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  change |(∑ i ∈ range (n+1), f (b+D*i)) - 1/(D:ℝ) * partSum p n| ≤ _
  rw [abs_le]
  constructor
  · field_simp
    linarith only [hhi, mul_nonneg hDr.le (hp.2.2 (n:ℤ))]
  · field_simp
    linarith only [hlo, mul_le_mul_of_nonneg_left hfb hDr.le,
      mul_nonneg hDr.le (hn (b+D*(n+1))), mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (hp.2.2 (n:ℤ))]

end Hook

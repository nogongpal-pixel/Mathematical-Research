import QProof.CenterSymm

/-! Identification of the recurrence with the over-q-binomial at t = 1. -/
namespace DK72
open Polynomial Finset
noncomputable section

/-- Equation (2.2) in Dousse--Kim, specialized to t = 1.
Here rect a b denotes the Gaussian binomial with top index a+b and
bottom index a. The sum is truncated at the smaller side of the rectangle. -/
def original (m n : ℕ) : ℕ[X] :=
  ∑ k ∈ range (min m n + 1), X^(k*(k+1)/2) * rect m (n-k) * rect k (m-k)

private theorem swap_rect (a b : ℕ) : rect a b = rect b a := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne a) (fac_ne b))
  rw [rec_fac a b, mul_comm (fac a), rec_fac b a, Nat.add_comm]

private theorem original_term {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    X^(k*(k+1)/2) * rect m (n-k) * rect k (m-k) = dist k n * rect (m-k) n := by
  have tri_eq : k*(k+1)/2 = tri k := by have h := tri_twice k; omega
  have dist_eq : dist k m = X^(tri k) * rect k (m-k) := by simpa only [Nat.add_sub_of_le hm] using staircase k (m-k)
  rw [sym_entry m n k hm hn, dist_eq, tri_eq, swap_rect m (n-k), mul_right_comm]

theorem original_eq_box (m n : ℕ) : original m n = box m n := by
  rw [original, box]
  refine Eq.trans (b := ∑ k ∈ range (min m n + 1), dist k n * rect (m-k) n) ?_ ?_
  · exact sum_congr rfl fun k hk => have h := mem_range.mp hk; original_term (by omega) (by omega)
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_left m n)))
  intro k hk hkn
  have h₁ := mem_range.mp hk
  have h₂ := mt mem_range.mpr hkn
  rw [dist_zero k n (by omega), zero_mul]

theorem original_coeff (m n j : ℕ) : (original m n).coeff j = F m n j := by
  rw [original_eq_box, box_coeff]

theorem original_unimodal_iff (m n : ℕ) :
    Unimodal (fun j => (original m n).coeff j) ↔ Unimodal (F m n) := by
  simp only [original_coeff]

end
end DK72

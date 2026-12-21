import QProof.Gauss
import QProof.CenterSmall
import Mathlib.Algebra.Polynomial.RingDivision
open Polynomial Finset
namespace DK72
noncomputable section

def fac : ℕ → ℕ[X]
  | 0 => 1
  | n+1 => fac n * line n

lemma line_add (m n : ℕ) : line n + X^(n+1) * line m = line (n+1+m) := by
  rw [line, line, line, Nat.add_assoc (n+1) m 1, sum_range_add _ (n+1) (m+1), Finset.mul_sum]
  simp only [pow_add]

lemma fac_ne (m : ℕ) : fac m ≠ 0 := by
  induction m with
  | zero => simp [fac]
  | succ m h => 
    have nz : line m ≠ 0 := fun e => by simpa [e] using line_coeff m 0
    exact mul_ne_zero h nz

lemma rec_fac : ∀ m n, rect m n * (fac m * fac n) = fac (m+n)
  | 0, n => by simp [rect, fac]
  | m+1, 0 => by simp [fac]
  | m+1, n+1 => by
    have a := rec_fac (m+1) n
    have b : rect m (n+1) * (fac m * fac (n+1)) = fac (m+1+n) := by
      simpa only [show m+(n+1)=m+1+n by omega] using rec_fac m (n+1)
    calc
      _ = rect (m+1) n * (fac (m+1) * fac n) * line n +
            X^(n+1) * (rect m (n+1) * (fac m * fac (n+1))) * line m := by
              rw [rect.eq_3, fac.eq_2 m, fac.eq_2 n]
              ring
      _ = fac (m+1+n) * (line n + X^(n+1) * line m) := by
              rw [a, b]
              ring
      _ = _ := by
              rw [line_add, Nat.add_assoc (m+1) n 1 |>.symm, fac.eq_2 (m+1+n)]
              rw [show n+1+m=m+1+n by omega]
termination_by m n => m+n


lemma prod_fac (m n k : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    dist k n * rect (m-k) n * (fac k * fac (n-k) * fac (m-k)) =
      X^(tri k) * fac (m+n-k) := by
  have e : dist k n = X^(tri k) * rect k (n-k) := by
    simpa only [Nat.add_sub_of_le hn] using staircase k (n-k)
  calc
    _ = X^(tri k) * (rect (m-k) n * (fac (m-k) *
           (rect k (n-k) * (fac k * fac (n-k))))) := by
      rw [e]
      ring
    _ = _ := by
      rw [rec_fac, Nat.add_sub_of_le hn, rec_fac, show m-k+n=m+n-k by omega]

lemma sym_entry (m n k : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
    dist k n * rect (m-k) n = dist k m * rect (n-k) m := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (fac_ne k) (fac_ne (n-k))) (fac_ne (m-k)))
  rw [prod_fac m n k hm hn, mul_right_comm (fac k), prod_fac n m k hn hm, Nat.add_comm m n]

lemma sym_box_le (m n : ℕ) (hmn : m ≤ n) : box m n = box n m := by
  rw [box, box]
  calc
    _ = ∑ k ∈ range (m+1), dist k m * rect (n-k) m :=
      sum_congr rfl fun k hk =>
        let e : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
        sym_entry m n k e (e.trans hmn)
    _ = _ := by
      apply sum_subset (range_mono (Nat.succ_le_succ hmn))
      exact fun k _ hk => by rw [dist_zero k m (by simpa [mem_range] using hk), zero_mul]

theorem F_symm (m n : ℕ) : F m n = F n m := by
  have sym : box m n = box n m :=
    (Nat.le_total m n).elim (sym_box_le m n) (fun h => (sym_box_le n m h).symm)
  funext j
  rw [← box_coeff, ← box_coeff, sym]

theorem either_short (m n : ℕ) (h : min m n ≤ 3) : Unimodal (F m n) := by
  by_cases hm : m ≤ 3
  · exact short_side m n hm
  · rw [F_symm]
    exact short_side n m (by omega)
end
end DK72


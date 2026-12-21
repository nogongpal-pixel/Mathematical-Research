import QProof.Center
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Polynomial Finset

namespace DK72
noncomputable section


/-- Ordinary partitions in an m by n rectangle, i.e. Gaussian binomials. -/
def rect : ℕ → ℕ → ℕ[X]
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1, n+1 => rect (m+1) n + X^(n+1) * rect m (n+1)
termination_by m n => m + n

/-- Choose k distinct marked sizes between 1 and n. -/
def dist : ℕ → ℕ → ℕ[X]
  | 0, _ => 1
  | _+1, 0 => 0
  | k+1, n+1 => dist (k+1) n + X^(n+1) * dist k n

/-- Convolution over the number of overlined parts. -/
def box (m n : ℕ) : ℕ[X] :=
  ∑ k ∈ range (m+1), dist k n * rect (m-k) n

def line (l : ℕ) : ℕ[X] := ∑ i ∈ range (l+1), X^i

/-- Sums of centered intervals of 1's. The parameter is twice the center. -/
inductive Strings : ℕ → ℕ[X] → Prop
  | zero (c : ℕ) : Strings c 0
  | atom (i l : ℕ) : Strings (2*i+l) (X^i * line l)
  | add {c : ℕ} {P Q : ℕ[X]} (p : Strings c P) (q : Strings c Q) : Strings c (P+Q)

def Sylvester : Prop := ∀ m n, Strings (m*n) (rect m n)

/-- Increasing to the left, decreasing to the right. -/
def Peak (c : ℕ) (P : ℕ[X]) : Prop :=
  ∀ j : ℕ, (2*j+1 ≤ c → P.coeff j ≤ P.coeff (j+1)) ∧
            (c ≤ 2*j+1 → P.coeff (j+1) ≤ P.coeff j)

theorem line_coeff (l d : ℕ) : (line l).coeff d = if d ≤ l then 1 else 0 := by
  simp [line, finset_sum_coeff, coeff_X_pow, Nat.lt_succ_iff]

theorem line_step (a : ℕ) :
    line a + (X:ℕ[X])^(a+1) = X * line a + 1 := by
  simpa only [line, mul_sum, ← pow_succ', pow_zero] using
    (sum_range_succ (fun k => (X:ℕ[X])^k) (a+1)).symm.trans
      (sum_range_succ' (fun k => (X:ℕ[X])^k) (a+1))

theorem line_prod_step (a b j : ℕ) :
    (line a * line b).coeff (j+1) + (if a+1 ≤ j+1 then (if j+1-(a+1) ≤ b then 1 else 0) else 0)
      = (line a * line b).coeff j + (if j+1 ≤ b then 1 else 0) := by
  simpa only [add_mul, mul_assoc, one_mul, coeff_add, coeff_X_mul, coeff_X_pow_mul', line_coeff] using
    congrArg (fun p => (p * line b).coeff (j+1)) (line_step a)

theorem line_prod_peak (a b : ℕ) : Peak (a+b) (line a * line b) :=
  fun j =>
    let e := line_prod_step a b j
    by split_ifs at e <;> omega

theorem Peak.shift {c : ℕ} {p : ℕ[X]} (h : Peak c p) (i : ℕ) :
    Peak (2*i+c) (X^i * p) :=
  fun j =>
    let old := h (j-i)
    by simp only [coeff_X_pow_mul']; split_ifs <;> first | omega | 
       (rw [show j+1-i = j-i+1 by omega]; omega)

theorem Peak.add {c : ℕ} {p q : ℕ[X]} (hp : Peak c p) (hq : Peak c q) :
    Peak c (p+q) := fun j =>
  ⟨fun h => by simpa only [coeff_add] using Nat.add_le_add ((hp j).1 h) ((hq j).1 h),
   fun h => by simpa only [coeff_add] using Nat.add_le_add ((hp j).2 h) ((hq j).2 h)⟩

theorem peak_zero (c : ℕ) : Peak c 0 := fun j => by simp

theorem atom_peak (i a k b : ℕ) :
    Peak (2*i+a+(2*k+b)) ((X^i*line a) * (X^k*line b)) := by
  simpa only [pow_add, mul_mul_mul_comm (X^i : ℕ[X]) (X^k) (line a) (line b),
    show 2*(i+k)+(a+b) = 2*i+a+(2*k+b) by omega] using
    (line_prod_peak a b).shift (i+k)

theorem atom_mul_peak (i a : ℕ) {d : ℕ} {Q : ℕ[X]} (hq : Strings d Q) :
    Peak (2*i+a+d) ((X^i * line a)*Q) :=
  match hq with
  | .zero _ => by simp [peak_zero]
  | .atom j b => atom_peak i a j b
  | .add u v => by simpa only [mul_add] using (atom_mul_peak i a u).add (atom_mul_peak i a v)

theorem mul_peak {c d : ℕ} {P Q : ℕ[X]} (hp : Strings c P) (hq : Strings d Q) :
    Peak (c+d) (P*Q) :=
  match hp with
  | .zero _ => by simp [peak_zero]
  | .atom i a => atom_mul_peak i a hq
  | .add u v => by simpa only [add_mul] using (mul_peak u hq).add (mul_peak v hq)

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + (k+1)

theorem tri_twice : ∀ k : ℕ, 2*tri k = k*(k+1)
  | 0 => rfl
  | k+1 => by rw [tri, mul_add, tri_twice k]; ring

theorem dist_zero : ∀ k n : ℕ, n < k → dist k n = 0
  | 0, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _+1, 0, _ => rfl
  | k+1, n+1, hk => by
    simp [dist, dist_zero (k+1) n (by omega), dist_zero k n (by omega)]

@[simp] theorem rect_right_zero (k : ℕ) : rect k 0 = 1 := by cases k <;> simp [rect]

theorem staircase : ∀ k l : ℕ, dist k (k+l) = X^(tri k) * rect k l
  | 0, l => by simp [dist, rect, tri]
  | k+1, 0 => by
    rw [Nat.add_zero, dist, dist_zero (k+1) k (by omega), show dist k k = _ from staircase k 0, tri, rect_right_zero, rect_right_zero, zero_add, pow_add]; ring
  | k+1, l+1 => by
    rw [← Nat.add_assoc, dist, staircase (k+1) l, show k+1+l = k+(l+1) by omega, staircase k (l+1),
        rect.eq_3 k l, tri]; simp only [pow_add]; ring
termination_by k l => k+l

theorem summand_peak (hs : Sylvester) (m n k : ℕ) (hkm : k ≤ m) (hkn : k ≤ n) :
    Peak (m*n+k) (dist k n * rect (m-k) n) :=
  let e : 2 * tri k + (k * (n-k) + (m-k)*n) = m*n+k := by
    have _h₁ := Nat.mul_le_mul_left k hkn
    have _h₂ := Nat.mul_le_mul_right n hkm
    rw [tri_twice, Nat.mul_sub, Nat.sub_mul, Nat.mul_succ]; omega
  let u : dist k n = X^(tri k) * rect k (n-k) := by
    simpa only [Nat.add_sub_of_le hkn] using staircase k (n-k)
  by simpa only [e, u, mul_assoc] using
      (mul_peak (hs k (n-k)) (hs (m-k) n)).shift (tri k)

private def mixed (m n : ℕ) : ℕ[X] :=
  ∑ k ∈ range (m+1), dist k (n+1) * rect (m-k) n

private theorem horizontal (m n : ℕ) :
    box (m+1) (n+1) = mixed (m+1) n + X^(n+1) * box m (n+1) := by
  rw [box, mixed, box, sum_range_succ _ (m+1), sum_range_succ _ (m+1),
    Nat.sub_self, rect.eq_1, rect.eq_1, add_right_comm _ _ (X ^ _ * _), Finset.mul_sum,
    ← sum_add_distrib]
  exact congrArg (· + dist (m+1) (n+1) * 1)
    (sum_congr rfl fun k hk =>
      let h := mem_range.mp hk
      by rw [show m+1-k = m-k+1 by omega, rect.eq_3, mul_add, mul_left_comm (dist k (n+1))])

private theorem vertical (m n : ℕ) :
    mixed (m+1) n = box (m+1) n + X^(n+1) * box m n := by
  rw [mixed, box, box, sum_range_succ' _ (m+1), sum_range_succ' _ (m+1),
    dist.eq_1, dist.eq_1, add_right_comm _ _ (X ^ _ * _), Finset.mul_sum,
    ← sum_add_distrib]
  exact congrArg (· + 1 * rect (m + 1 - 0) n)
    (sum_congr rfl fun k _ =>
      by rw [Nat.succ_sub_succ_eq_sub, dist.eq_3, add_mul, mul_assoc])

theorem box_step (m n : ℕ) :
    box (m+1) (n+1) = box (m+1) n + X^(n+1)*(box m (n+1) + box m n) := by
  rw [horizontal, vertical, mul_add, add_comm (X ^ _ * box m (n+1)), add_assoc]

@[simp] theorem box_zero_left (n : ℕ) : box 0 n = 1 := by simp [box, dist, rect]

@[simp] theorem box_zero_right (m : ℕ) : box m 0 = 1 := by
  simp [box, sum_range_succ' _ m, dist]

/-- A proof of the coefficient identity from the defining recurrence of F. -/
theorem box_coeff : ∀ m n d : ℕ, (box m n).coeff d = F m n d
  | 0, n, d => by simp [F, coeff_one]
  | m+1, 0, d => by simp [F, coeff_one]
  | m+1, n+1, d => by
    simp only [box_step, coeff_add, coeff_X_pow_mul', F.eq_3,
      box_coeff (m+1) n d, box_coeff m (n+1) (d-(n+1)), box_coeff m n (d-(n+1))]
termination_by m n _ => m+n

/-- Dousse--Kim equation (2.2) at t = 1. -/
theorem expansion (m n d : ℕ) (hmn : m ≤ n) :
    F m n d = ∑ k ∈ range (m+1), (X^(tri k) * rect k (n-k) * rect (m-k) n).coeff d := by
  rw [← box_coeff, box, finset_sum_coeff]
  exact sum_congr rfl fun k hk =>
    let h := mem_range.mp hk
    let e : dist k n = X^(tri k) * rect k (n-k) := by
      simpa only [Nat.add_sub_of_le (show k ≤ n by omega)] using staircase k (n-k)
    congrArg (fun P => (P * rect (m-k) n).coeff d) e

/-- Sylvester's Gaussian unimodality implies both outside signs. -/
theorem wings (m n : ℕ) (hmn : m ≤ n) (hs : Sylvester) : Wings m n :=
  let H := fun k (hk : k ∈ range (m+1)) =>
    let h := mem_range.mp hk
    summand_peak hs m n k (by omega) (by omega)
  ⟨fun j hj => by
      simpa only [← box_coeff, box, finset_sum_coeff] using
        (Finset.sum_le_sum (s := range (m+1)) (fun k hk =>
          (H k hk j).1 (by omega))),
   fun j hj => by
      simpa only [← box_coeff, box, finset_sum_coeff] using
        (Finset.sum_le_sum (s := range (m+1)) (fun k hk =>
          (H k hk j).2 (by have := mem_range.mp hk; omega)))⟩

/-- The two remaining mathematical inputs separate the Gaussian factors
    from the curvature of the full overpartition polynomial. -/
theorem unimodal_of_sylvester_of_central (m n : ℕ) (hmn : m ≤ n)
    (hs : Sylvester) (hc : Central m n) : Unimodal (F m n) :=
  unimodal_of_central (wings m n hmn hs) hc

end
end DK72


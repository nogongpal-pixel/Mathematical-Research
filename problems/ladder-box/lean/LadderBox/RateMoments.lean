import LadderBox.BulkAverage

/-! # Averaging the ordered sector polynomials of Section 6 -/

noncomputable section
namespace LadderBox.Rates
open Finset Sector

def U (n : ℕ) : ℝ := (n:ℝ)^2*tieMass n/(2*(2*n-1))
def P (n : ℕ) : ℝ := ((n:ℝ)-1)*U n
def D (n : ℕ) : ℝ := n*U n
def J (n : ℕ) : ℝ := (n:ℝ)*(n-1)/4-P n
def M (n : ℕ) : ℝ := n/2

def mean (n : ℕ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :=
  average n (fun a b => f (min a b : ℕ) (max a b : ℕ)
    (if a = b then 1 else 0) (if a+1=b ∨ b+1=a then 1 else 0))

def sym (n : ℕ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (h s d e : ℝ) :=
  (f ((n+s-h)/2) ((n+s+h)/2) d e + f ((n-s-h)/2) ((n-s+h)/2) d e)/2

private theorem upper (n : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ k p, n < p → f k p = 0) :
    (∑ k ∈ range (n+1), ∑ p ∈ range (n+1), if k ≤ p then f k p else 0) =
    ∑ t ∈ range (n+1), ∑ k ∈ range (n-t+1), f k (k+t) := by
  calc
    _ = ∑ k ∈ range (n+1), ∑ t ∈ range (n+1), f k (k+t) := by
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      have h := sum_range_add (fun p => if k ≤ p then f k p else 0) k (n-k+1)
      rw [show k+(n-k+1) = n+1 by omega] at h
      rw [h, sum_eq_zero (fun p hp => if_neg (not_le.mpr (mem_range.mp hp))), zero_add]
      simp only [Nat.le_add_right, if_true]
      exact sum_subset (range_mono (by omega)) fun t _ ht =>
        hf _ _ (by simp only [mem_range] at ht; omega)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun t ht => Eq.symm ?_
      exact sum_subset (range_mono (by omega)) fun k _ hk =>
        hf _ _ (by simp only [mem_range] at hk; omega)

theorem average_sorted (n : ℕ) (f : ℕ → ℕ → ℝ) :
    average n (fun k p => f (min k p) (max k p)) =
    ∑ t ∈ range (n+1), ((if t=0 then 1 else 2) / (4:ℝ)^n) *
      ∑ k ∈ range (n-t+1), f k (k+t) * diagWeight n t k := by
  let V (k p : ℕ) := (if k=p then (1:ℝ) else 2) *
    ((n.choose k : ℝ) * n.choose p / 4^n) * f k p
  let U (k p : ℕ) := if k ≤ p then V k p else 0
  have m : average n (fun k p => f (min k p) (max k p)) =
      ∑ k ∈ range (n+1), ∑ p ∈ range (n+1), U k p := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    conv_rhs => rw [two_mul]; rhs; rw [sum_comm]
    simp only [average, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun p _ => ?_
    rcases lt_trichotomy k p with h|h|h
    · simp [U, V, h.le, h.ne, not_le.mpr h]; ring
    · subst p; simp [U, V]; ring
    · simp [U, V, h.le, h.ne, not_le.mpr h]; ring
  rw [m, show U = (fun k p => if k ≤ p then V k p else 0) from rfl,
    upper n V (fun k p hp => by simp [V, Nat.choose_eq_zero_of_lt hp])]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : k = k+t ↔ t=0 := by omega
  simp only [V, he, diagWeight]
  ring

private theorem mean_diag (n : ℕ) (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    mean n f =
    ∑ t ∈ range (n+1), ((if t=0 then 1 else 2) / (4:ℝ)^n) *
      ∑ k ∈ range (n-t+1),
        f k (k+(t:ℝ)) (if t=0 then 1 else 0) (if t=1 then 1 else 0) * diagWeight n t k := by
  let F (k p : ℕ) := f k p (if k=p then 1 else 0) (if k+1=p then 1 else 0)
  have he : mean n f = average n (fun k p => F (min k p) (max k p)) := by
    unfold mean
    congr 1
    funext k p
    unfold F
    simp only [show min k p = max k p ↔ k=p by omega,
        show min k p + 1 = max k p ↔ k+1=p ∨ p+1=k by omega]
  rw [he, average_sorted]
  refine sum_congr rfl fun t _ => congrArg (_ * ·) (sum_congr rfl fun k _ => ?_)
  unfold F
  simp only [show k=k+t ↔ t=0 by omega, show k+1=k+t ↔ t=1 by omega, Nat.cast_add]

private theorem diag_sym {n t : ℕ} (ht : t ≤ n) (f : ℝ → ℝ → ℝ → ℝ → ℝ) (d e : ℝ) :
    (∑ k ∈ range (n-t+1), f k (k+(t:ℝ)) d e * diagWeight n t k) =
    ∑ k ∈ range (n-t+1), sym n f t (2*(k:ℝ)+t-n) d e * diagWeight n t k := by
  let v (k : ℕ) := f k (k+(t:ℝ)) d e * diagWeight n t k
  have h (k : ℕ) (hk : k ∈ range (n-t+1)) :
      sym n f t (2*(k:ℝ)+t-n) d e * diagWeight n t k =
        (v k + v (n-t+1-1-k))/2 := by
    have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
    simp only [v, diagWeight, Nat.add_sub_cancel, Nat.cast_sub hk', Nat.cast_sub ht, sym]
    rw [Nat.choose_symm_of_eq_add (show n = (n-t-k) + (k+t) by omega),
        Nat.choose_symm_of_eq_add (show n = (n-t-k+t) + k by omega)]
    ring_nf
  rw [sum_congr rfl h, ← Finset.sum_div, sum_add_distrib, sum_range_reflect v]
  exact (show _ = ((∑ k ∈ range (n-t+1), v k) + ∑ k ∈ range (n-t+1), v k)/2 from
    by unfold v; ring)

private theorem diag_eval {n t : ℕ} (hn : 0<n) (ht : t ≤ n)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (d e a b : ℝ)
    (hs : ∀ s, sym n f t s d e = a+b*s^2) :
    ((if t=0 then 1 else 2) / (4:ℝ)^n) *
      (∑ k ∈ range (n-t+1), f k (k+(t:ℝ)) d e * diagWeight n t k) =
      (a+b*((n:ℝ)^2-t^2)/(2*n-1))*gapMass n t := by
  have hp : 0 < ∑ k ∈ range (n-t+1), diagWeight n t k := by
    rw [diagWeight_sum ht]
    exact_mod_cast Nat.choose_pos (show n-t ≤ 2*n by omega)
  have h := condMoment_two hn ht
  rw [condMoment, div_eq_iff hp.ne'] at h
  rw [diag_sym ht, gapMass_eq_sum ht, Nat.cast_sum]
  simp only [hs, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, h]
  simp only [diagWeight, Nat.cast_mul]
  ring

theorem den_ne_zero {n : ℕ} (hn : 0<n) : 2*(n:ℝ)-1 ≠ 0 :=
  ne_of_gt (sub_pos.mpr (one_lt_mul_of_lt_of_le one_lt_two (Nat.one_le_cast.mpr hn)))

private theorem main_sum {n : ℕ} (hn : 0<n) (a b c d u v : ℝ) :
    (∑ t ∈ range (n+1),
      (a+b*t+c*t^2+d*t^3+(u+v*t)*((n:ℝ)^2-t^2)/(2*n-1))*gapMass n t) =
      a+b*n*tieMass n+c*n/2+d*n^2*tieMass n+u*n/2+
      v*((n:ℝ)^3*tieMass n-n^2*tieMass n)/(2*n-1) := by
  let N := (n:ℝ)
  calc
    _ = (a+u*N^2/(2*N-1))*(∑ t ∈ range (n+1), gapMass n t) +
        (b+v*N^2/(2*N-1))*gapMoment n 1 +
        (c-u/(2*N-1))*gapMoment n 2 + (d-v/(2*N-1))*gapMoment n 3 := by
      simp only [gapMoment, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun t _ => by unfold N; ring
    _ = _ := by
      rw [gapMass_sum, gapMoment_one, gapMoment_two, gapMoment_three]
      unfold N
      have hd := den_ne_zero hn
      simp only [div_eq_mul_inv]
      linear_combination (u*n/2) * mul_inv_cancel₀ hd
theorem mean_formula {n : ℕ} (hn : 0<n) (f : ℝ → ℝ → ℝ → ℝ → ℝ)
    (a b c d u v A B C D : ℝ)
    (hmain : ∀ h s, sym n f h s 0 0 = a+b*h+c*h^2+d*h^3+(u+v*h)*s^2)
    (hzero : ∀ s, sym n f 0 s 1 0 - sym n f 0 s 0 0 = A+B*s^2)
    (hone : ∀ s, sym n f 1 s 0 1 - sym n f 1 s 0 0 = C+D*s^2) :
    mean n f =
      a+b*n*tieMass n+c*n/2+d*n^2*tieMass n+u*n/2+
      v*((n:ℝ)^3*tieMass n-n^2*tieMass n)/(2*n-1)+
      (A+B*(n:ℝ)^2/(2*n-1))*tieMass n+
      (C+D*((n:ℝ)^2-1)/(2*n-1))*(2*n*tieMass n/(n+1)) := by
  rw [mean_diag]
  calc
    _ = ∑ t ∈ range (n+1),
        ((a+b*t+c*t^2+d*t^3+(u+v*t)*((n:ℝ)^2-t^2)/(2*n-1))*gapMass n t +
        (if t=0 then (A+B*(n:ℝ)^2/(2*n-1))*gapMass n 0 else 0) +
        (if t=1 then (C+D*((n:ℝ)^2-1)/(2*n-1))*gapMass n 1 else 0)) := by
      refine sum_congr rfl fun t ht => ?_
      have ht' := Nat.le_of_lt_succ (mem_range.mp ht)
      by_cases h₀ : t = 0
      · subst t
        have he := diag_eval hn ht' f 1 0 (a+A) (u+B) (by
          intro s
          rw [Nat.cast_zero]
          linear_combination hzero s + hmain 0 s)
        simp only [if_true, if_neg zero_ne_one] at he ⊢
        rw [he]
        push_cast
        ring
      by_cases h₁ : t = 1
      · subst t
        have he := diag_eval hn ht' f 0 1 (a+b+c+d+C) (u+v+D) (by
          intro s
          rw [Nat.cast_one]
          linear_combination hone s + hmain 1 s)
        simp only [if_true, if_neg one_ne_zero] at he ⊢
        rw [he]
        push_cast
        ring
      simpa only [if_neg h₀, if_neg h₁, add_zero] using diag_eval hn ht' f 0 0 _ _ (hmain t)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, main_sum hn, sum_ite_eq', sum_ite_eq',
        if_pos (mem_range.mpr (by omega)), if_pos (mem_range.mpr (by omega)),
        gapMass_zero, gapMass_one]

end LadderBox.Rates
end

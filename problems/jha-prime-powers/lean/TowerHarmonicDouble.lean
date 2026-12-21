import Four.TowerExtra
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals

namespace Four.Tower.Harmonic
open Finset
variable {F : Type*} [Field F]
private abbrev C (n k : ℕ) : F := n.choose k
def finiteH (n : ℕ) : F := ∑ i ∈ range n, ((i:F)+1)⁻¹
private def D (n k : ℕ) : F := finiteH (n-k)-finiteH k
private def W (n k : ℕ) : F :=
  (C n k : F)^2 * ((k:F)⁻¹^2 - 2 * D n k * (k:F)⁻¹)
private def G (n k : ℕ) : F :=
  (C n k : F)^2 * ((k:F)^2 * D n k + k)
private def E (n k : ℕ) : F :=
  (C n k : F)^2 * (1 - 2 * (2*(n:F)-k) * D n k)

private theorem Hstep (n : ℕ) : finiteH (n+1) = (finiteH n : F) + ((n:F)+1)⁻¹ := by
  simp only [finiteH,sum_range_succ]

private theorem Dstep {n k : ℕ} (hk : k < n) :
    D n (k+1) = (D n k : F) - ((n:F)-k)⁻¹ - ((k:F)+1)⁻¹ := by
  unfold D
  rw [Hstep k,show n-k=n-(k+1)+1 by omega,Hstep]
  rw [show ((n-(k+1):ℕ):F)+1=(n:F)-k by rw [Nat.cast_sub (by omega : k+1≤n),Nat.cast_succ]; ring]
  ring

private theorem steprow {n k : ℕ} (hk : k≤n) :
    (C n (k+1):F)*((k:F)+1) = C n k*((n:F)-k) := by
  have h := congrArg (fun j : ℕ => (j:F)) (Nat.choose_succ_right_eq n k)
  simpa [C,Nat.cast_sub hk] using h

private theorem stepcol {n k : ℕ} (hk : k≤n+1) :
    (C n k:F)*((n:F)+1) = C (n+1) k*((n:F)+1-k) := by
  have h := congrArg (fun j : ℕ => (j:F)) (Nat.choose_mul_succ_eq n k)
  simpa [C,Nat.cast_sub hk] using h

private theorem deltaG {n : ℕ} (hn : ∀ j, 0<j → j≤n → (j:F)≠0)
    (k : ℕ) (hk : k ≤ n) :
    G n (k+1) - G n k =
      (n:F)*(C n k:F)^2*(((n:F)-2*k) * D n k - 1) := by
  by_cases he : k=n
  · subst k; simp [G,C]; ring
  have h₁ : (k:F)+1≠0 := by simpa using hn (k+1) (by omega) (by omega)
  have h₂ : (n:F)-k≠0 := by simpa [Nat.cast_sub hk] using hn (n-k) (by omega) (by omega)
  have hc := eq_div_iff h₁ |>.mpr (steprow (F:=F) hk)
  unfold G
  rw [hc,Dstep (by omega)]
  push_cast
  field_simp
  ring

private theorem E_total {n : ℕ} (hn0 : 0<n) (hn : ∀ j, 0<j → j≤n → (j:F)≠0)
    (h2 : (2:F)≠0) : ∑ k ∈ range (n+1), E (F:=F) n k = 0 := by
  have symD (k : ℕ) (hk : k ≤ n) : D (F:=F) n (n-k) = -D n k := by
    simp only [D,show n-(n-k)=k by omega];ring
  let f := fun k => (C n k : F)^2*D n k
  have hsym_sum : (∑ k ∈ range (n+1), f k) = -∑ k ∈ range (n+1), f k := by
    calc
      _ = ∑ k ∈ range (n+1), f ((n+1)-1-k) := (sum_range_reflect f _).symm
      _ = ∑ k ∈ range (n+1), -f k := by
        apply sum_congr rfl
        intro k hk
        have hk' : k ≤ n := by have := mem_range.mp hk; omega
        simp only [Nat.add_sub_cancel, f, C, Nat.choose_symm hk',symD k hk', mul_neg]
      _ = _ := sum_neg_distrib _
  have hzero : ∑ k ∈ range (n+1), f k = 0 := by
    have hx : (2:F)*(∑ k ∈ range (n+1),f k)=0 := by linear_combination hsym_sum
    exact (mul_eq_zero.mp hx).resolve_left h2
  have ht := sum_congr rfl (fun k (hk : k ∈ range (n+1)) =>
    deltaG hn k (by have := mem_range.mp hk;omega))
  have hx : ∑ k ∈ range (n+1), ((G n (k+1) : F)-G n k) = 0 := by
    rw [sum_range_sub]; simp [G,C]
  rw [hx] at ht
  have hpoint (k : ℕ) : (n:F)*(C n k:F)^2*(((n:F)-2*k) * D n k - 1) =
      -(n:F)*E n k - 3*(n:F)^2*f k := by unfold E f; ring
  simp_rw [hpoint,sum_sub_distrib,← mul_sum,hzero,mul_zero,sub_zero] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (neg_ne_zero.mpr (hn n hn0 le_rfl))

private theorem deltaW {n k : ℕ} (hk0 : 0<k) (hk : k ≤ n+1)
    (hn : ∀ j, 0<j → j≤n+1 → (j:F)≠0) :
    ((n:F)+1)^2*(W (n+1) k - W n k) = E (n+1) k := by
  have hn' : (n:F)+1≠0 := by simpa using hn (n+1) (by omega) le_rfl
  have hk' := hn k hk0 hk
  by_cases he : k=n+1
  · subst k; simp [W,C,E]; field_simp;ring
  have hc := eq_div_iff hn' |>.mpr (stepcol (F:=F) hk)
  have hnk : n+1-k = n-k+1 := by omega
  have ht : (n:F)+1-k≠0 := by simpa [Nat.cast_sub hk] using hn (n+1-k) (by omega) (by omega)
  have hd : (D n k : F) = D (n+1) k - ((n:F)+1-k)⁻¹ := by
    unfold D;rw [hnk,Hstep]
    rw [← Nat.cast_add_one,← hnk,Nat.cast_sub hk,Nat.cast_succ]; ring
  unfold W E
  rw [hc,hd]
  push_cast
  field_simp
  ring

/-- Second-order interpolation identity for ordinary binomial coefficients. -/
theorem harmonic_double {n : ℕ} (hn : ∀ j, 0<j → j≤n → (j:F)≠0)
    (h2 : (2:F)≠0) :
    ∑ i ∈ range n, ((n.choose (i+1):F)^2 *
      (((i:F)+1)⁻¹^2 - 2*(finiteH (n-(i+1)) - finiteH (i+1))*((i:F)+1)⁻¹)) =
      2*finiteH n ^2 + ∑ i ∈ range n, ((i:F)+1)⁻¹^2 := by
  suffices h : ∑ i ∈ range n, W (F:=F) n (i+1) =
      2*(finiteH n:F)^2 + ∑ i ∈ range n, ((i:F)+1)⁻¹^2 by
    simpa only [W,C,D,Nat.cast_succ] using h
  induction n with
  | zero => simp [finiteH]
  | succ n ih =>
    have hn' : (n:F)+1≠0 := by simpa using hn (n+1) (by omega) le_rfl
    have ht := E_total (n:=n+1) (by omega) hn h2
    rw [sum_range_succ' (f := E (F:=F) (n+1)) (n+1)] at ht
    have h₀ : E (F:=F) (n+1) 0 = 1 - 4*((n:F)+1)*finiteH (n+1) := by
      simp only [E,C,D,Nat.choose_zero_right,Nat.cast_succ,Nat.sub_zero,Nat.cast_zero,sub_zero,show finiteH 0 = (0:F) by simp [finiteH]]
      ring
    rw [h₀] at ht
    have hu := sum_congr rfl (fun i (hi : i ∈ range (n+1)) =>
      deltaW (k:=i+1) (by omega) (by have := mem_range.mp hi;omega) hn)
    rw [← mul_sum,sum_sub_distrib] at hu
    have hr : W n (n+1) = (0:F) := by simp [W,C]
    rw [sum_range_succ (f:= fun i => W (F:=F) n (i+1)),hr,add_zero,ih (fun j h g => hn j h (by omega))] at hu
    rw [Hstep] at ht ⊢
    rw [sum_range_succ (f := fun i => ((i:F)+1)⁻¹^2)]
    have hp := inv_mul_cancel₀ hn'
    linear_combination (norm := ring_nf) ((n:F)+1)⁻¹^2 * (hu + ht) -
      ((∑ i ∈ range (n+1), W (F:=F) (n+1) (i+1)) -
      (2*(finiteH n:F)^2 + ∑ i ∈ range n, ((i:F)+1)⁻¹^2)) * (((n:F)+1)⁻¹*((n:F)+1)+1) * hp +
      4 * (finiteH n:F)*((n:F)+1)⁻¹ * hp + 4*((n:F)+1)⁻¹^2 * hp

end Four.Tower.Harmonic

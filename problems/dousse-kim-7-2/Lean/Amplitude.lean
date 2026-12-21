import PhaseBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A quadratic estimate for the product amplitude in the central arc. -/
namespace DK72.Phase
open Finset Real
noncomputable section

theorem cubic_sin_lower {x : ℝ} (hx : 0 ≤ x) :
    x - x^3/6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => sin t - t + t^3/6
  have hf : ∀ t, HasDerivAt f (cos t - 1 + 3*t^2/6) t := fun t => by simpa only [f, id_eq, Nat.cast_ofNat, Nat.reduceSub, mul_one] using ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).add (((hasDerivAt_id t).pow 3).div_const 6)
  have hm := monotone_of_hasDerivAt_nonneg (f := f) (f' := fun t => cos t - 1 + 3*t^2/6) hf (fun t => show (0:ℝ) ≤ cos t - 1 + 3*t^2/6 by linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
  have hv := hm hx
  simp [f] at hv
  linarith

private theorem sin_approx {x : ℝ} (hx : 0 ≤ sin x) (m : ℕ) :
    |sin (m*x)| ≤ m * sin x := by
  induction m
  · simp
  rename_i m ih
  rw [Nat.cast_succ, add_mul, one_mul, sin_add, add_mul, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
  rw [abs_mul, abs_of_nonneg hx]; exact mul_le_of_le_one_left hx (abs_cos_le_one _)

theorem amp_upper {θ : ℝ} {k : ℕ} (ht : 0 ≤ θ) (ha : ((k:ℝ)+1)*θ < 2*π) :
    amp θ k ≤ (k:ℝ)+1 := by
  by_cases hθ : θ = 0
  · simp [amp, hθ]
  have hp : 0 < θ := lt_of_le_of_ne ht (Ne.symm hθ)
  have hs : 0 < sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [show 0 ≤ (k:ℝ)*θ by positivity])
  rw [amp, if_neg hθ, div_le_iff₀ hs, mul_div_assoc]
  exact (le_abs_self _).trans (by simpa only [Nat.cast_add_one] using sin_approx hs.le (k+1))

theorem amp_lower {θ : ℝ} {k : ℕ} (ht : 0 ≤ θ) (ha : ((k:ℝ)+1)*θ < 2*π) :
    ((k:ℝ)+1) * (1 - ((k:ℝ)+1)^2 * θ^2 / 24) ≤ amp θ k := by
  by_cases hθ : θ = 0
  · simp [amp, hθ]
  have hp : 0 < θ := lt_of_le_of_ne ht (Ne.symm hθ)
  have hs : 0 < sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [show 0 ≤ (k:ℝ)*θ by positivity])
  have hx : 0 ≤ sin (((k:ℝ)+1)*θ/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  rw [amp, if_neg hθ]
  refine le_trans ?_ (div_le_div_of_nonneg_left hx hs (Real.sin_le (by positivity)))
  rw [le_div_iff₀ (by positivity : 0 < θ/2)]
  refine le_trans (le_of_eq ?_) (cubic_sin_lower (by positivity))
  ring

private def Pres (a b l : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ l ∧ a*(1-l) ≤ b

private lemma Pres.mul {a b c e l r : ℝ} (h : Pres a b l) (g : Pres c e r) :
    Pres (a*c) (b*e) (l+r) := by
  obtain ⟨ha,hb,hl,hab⟩ := h
  obtain ⟨hc,he,hr,hce⟩ := g
  refine ⟨mul_nonneg ha hc, mul_nonneg hb he, add_nonneg hl hr, ?_⟩
  by_cases hsum : 1 ≤ l+r
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) (sub_nonpos.mpr hsum)).trans (mul_nonneg hb he)
  refine le_trans ?_ (mul_le_mul hab hce (mul_nonneg hc (by linarith)) hb)
  rw [mul_mul_mul_comm a (1-l) c (1-r)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha hc)
  nlinarith

private lemma pres_factor {θ : ℝ} {i n : ℕ} (ht : 0 ≤ θ)
    (ha : (((n+i:ℕ):ℝ)+1)*θ < 2*π) :
    Pres (amp 0 (n+i) / amp 0 i) (amp θ (n+i) / amp θ i)
      ((((n+i:ℕ):ℝ)+1)^2 * θ^2 / 24) := by
  have hi : ((i:ℝ)+1)*θ < 2*π := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) ht) ha
  have h₁ := amp_pos ht ha
  have h₂ := amp_pos ht hi
  have h₃ := amp_upper ht hi
  have h₄ := amp_lower ht ha
  have hzero (j : ℕ) : amp 0 j = (j:ℝ)+1 := by simp [amp]
  rw [hzero, hzero]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  rw [div_mul_eq_mul_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left h₁.le h₂ h₃)
  exact div_le_div_of_nonneg_right h₄ (by positivity)

private def loss (m n θ : ℝ) : ℝ :=
  m * (n^2 + n*(m+1) + (m+1)*(2*m+1)/6) * θ^2 / 24

private lemma mag_detail {θ : ℝ} {m n : ℕ} (ht : 0 ≤ θ)
    (ha : ((m:ℝ)+n)*θ < 2*π) :
    Pres (mag 0 m n) (mag θ m n) (loss m n θ) := by
  induction m
  · simp [Pres, mag, loss]
  rename_i m ih
  have hs : ((m:ℝ)+n)*θ < 2*π := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) ht) ha
  have hl : (((n+m:ℕ):ℝ)+1)*θ < 2*π := by simpa only [Nat.cast_add, Nat.cast_succ, add_comm (m:ℝ) (n:ℝ), add_right_comm, add_assoc, add_left_comm] using ha
  have hp := (ih hs).mul (pres_factor ht hl)
  have eq : loss (↑(m+1:ℕ)) n θ = loss m n θ + (((n+m:ℕ):ℝ)+1)^2 * θ^2 / 24 := by simp only [loss, Nat.cast_succ, Nat.cast_add]; ring
  simpa only [mag, prod_range_succ, eq] using hp

private lemma loss_approx {m n N : ℝ} (θ : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hmN : m ≤ N) (hnN : n ≤ N) (hN : 100 ≤ N) :
    loss m n θ ≤ 5*m*N^2*θ^2/48 := by
  have h₁ : n^2 + n*(m+1) + (m+1)*(2*m+1)/6 ≤ N^2 + N*(N+1) + (N+1)*(2*N+1)/6 := by gcongr
  have h₂ : N^2 + N*(N+1) + (N+1)*(2*N+1)/6 ≤ 5*N^2/2 := by nlinarith
  rw [loss]
  refine le_trans ?_ (le_of_eq (show m * (5*N^2/2) * θ^2 / 24 = 5*m*N^2*θ^2/48 by ring))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.trans h₂) hm) (sq_nonneg θ)) (by norm_num)

theorem mag_lower {θ : ℝ} {m n k : ℕ} (ht : 0 ≤ θ) (ha : ((m:ℝ)+n)*θ < 2*π)
    (hmn : m ≤ n) (hn : 100 ≤ n) (hk : k ≤ m) :
    mag 0 (m-k) n * mag 0 k (n-k) * (1 - 5*(m:ℝ)*n^2*θ^2/48) ≤
      mag θ (m-k) n * mag θ k (n-k) := by
  have hl : ((m-k:ℕ):ℝ) + (n:ℝ) ≤ m+n := by gcongr; omega
  have hr : (k:ℝ) + ((n-k:ℕ):ℝ) ≤ m+n := by gcongr; omega
  have left := mag_detail ht (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hl ht) ha)
  have right := mag_detail ht (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr ht) ha)
  have hN : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hL := loss_approx (m := ((m-k : ℕ) : ℝ)) θ (by positivity) (Nat.cast_nonneg n) (by exact_mod_cast show m-k ≤ n by omega) le_rfl hN
  have hR := loss_approx (m := (k : ℝ)) (n := ((n-k:ℕ):ℝ)) θ (by positivity) (by positivity) (by exact_mod_cast show k ≤ n by omega) (by exact_mod_cast Nat.sub_le n k) hN
  apply (left.mul right).2.2.2.trans'
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg left.1 right.1)
  refine sub_le_sub_left ((add_le_add hL hR).trans_eq ?_) _
  rw [Nat.cast_sub hk]; ring

end
end DK72.Phase

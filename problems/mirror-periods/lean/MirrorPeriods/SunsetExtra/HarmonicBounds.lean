module

public import MirrorPeriods.SunsetExtra.Alternating
public import MirrorPeriods.SunsetExtra.AmbientSymmetry

/-!
# Two estimates for the first ambient harmonic coefficient
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset
variable {n m d : ℕ}

theorem hNumber_add_bound (a b : ℕ) :
    hNumber (a+b) ≤ hNumber a + hNumber b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,hNumber_succ,hNumber_succ,← add_assoc]
    exact add_le_add ih (inv_anti₀ (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]))

theorem hNumber_sum_bound {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    hNumber (∑ i ∈ s, d i) ≤ ∑ i ∈ s, hNumber (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (hNumber_add_bound _ _).trans (add_le_add le_rfl ih)

theorem hNumber_gap_lower (hd : d ≤ m) :
    2*((m:ℝ)-d) / ((m:ℝ)+d+1) ≤ hNumber m - hNumber d := by
  induction m, hd using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    rw [hNumber_succ,add_sub_right_comm]
    apply le_trans _ (add_le_add ih (le_refl (((m:ℝ)+1)⁻¹)))
    push_cast
    field_simp
    nlinarith [show (d:ℝ) ≤ m by exact_mod_cast h,sq_nonneg ((m:ℝ)-d)]

private theorem tangent_gap {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (m : ℕ) :
    2*((m:ℝ)-u) / ((m:ℝ)+u+1) - (2*(2*m+1) / ((m:ℝ)+u+1)^2) * (x-u) ≤
      2*((m:ℝ)-x) / ((m:ℝ)+x+1) := by
  field_simp
  linear_combination (2*(m:ℝ)+1) * sq_nonneg (x-u)

theorem harmonicBlock_lower (hn : 4 ≤ n) (hm : 12 ≤ m)
    {d : Fin n → ℕ} (hd : ∑ i, d i = m) :
    3*((n:ℝ)-1) ≤ 2*((n:ℝ)*hNumber m - ∑ i, hNumber (d i)) := by
  let u := (m:ℝ)/n
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (12:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (n:ℝ) := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have he : (n:ℝ) * u = m := mul_div_cancel₀ _ hp.ne'
  have hu' := mul_le_mul_of_nonneg_right hn' hu
  have h₁ : ∀ i, 2*((m:ℝ)-u) / ((m:ℝ)+u+1) -
      (2*(2*m+1) / ((m:ℝ)+u+1)^2) * ((d i:ℝ)-u) ≤ hNumber m - hNumber (d i) := by
    intro i
    have hi : d i ≤ m := hd ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (tangent_gap (Nat.cast_nonneg _) hu m).trans (hNumber_gap_lower hi)
  have hs := Finset.sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_sub_distrib,sum_const,← mul_sum,sum_sub_distrib,← Nat.cast_sum,hd,
    sum_const,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin] at hs
  simp only [nsmul_eq_mul,he,sub_self,mul_zero,sub_zero] at hs
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left (show 3*u+3 ≤ m by linarith)
    (show 0 ≤ (n:ℝ)-1 by linarith)]

def harmonicScale (n : ℕ) := ((n:ℝ)-1)/n

theorem harmonicScale_pos (hn : 4 ≤ n) : 0 < harmonicScale n := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by linarith)

theorem scaled_ambientCoeff_one (hn : 4 ≤ n) (m : ℕ) :
    n * ambientCoeff n m 1 =
      ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, kernel m d *
        (2*((n:ℝ)*hNumber m - ∑ i, hNumber (d i))) := by
  have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  rw [ambientCoeff_one (by omega),moment_eq_kernel,mul_sub,mul_sum,Finset.mul_sum,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  field_simp

theorem ambientCoeff_one_lower (hn : 4 ≤ n) (hm : 12 ≤ m) :
    3 * harmonicScale n * moment n m ≤ ambientCoeff n m 1 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ hp
  rw [scaled_ambientCoeff_one hn,harmonicScale,moment_eq_kernel,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonicBlock_lower hn hm
    (mem_piAntidiag.mp hd).1) (show 0 ≤ kernel m d by unfold kernel; positivity))
  exact le_of_eq (by field_simp)

theorem ambientCoeff_one_upper (hn : 4 ≤ n) (m : ℕ) :
    ambientCoeff n m 1 ≤ 2 * harmonicScale n * hNumber m * moment n m := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ hp
  rw [scaled_ambientCoeff_one hn,harmonicScale,moment_eq_kernel,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have h := hNumber_sum_bound univ d
  rw [(mem_piAntidiag.mp hd).1] at h
  have hk : 0 ≤ kernel m d := by unfold kernel; positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hk]

end MirrorPeriods.Sunset

module

public import MirrorPeriods.SunsetExtra.Geometry
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Fourier expansion and a multinomial bound for the walk moments
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset
open scoped ComplexConjugate

variable {n : ℕ}

/-- Unnormalized moment. -/
def rawMoment (n m : ℕ) := ∫ x, height x ^ m ∂torus n

/-- Squared multinomial kernel of the sunset periods. -/
def kernel (m : ℕ) (d : Fin n → ℕ) : ℝ :=
  (Nat.multinomial univ d : ℝ)^2 / (n:ℝ)^(2*m)

def walkMonomial (d : Fin n → ℕ) (x : Angles n) := ∏ i, step (x i) ^ d i

@[fun_prop] theorem continuous_walkMonomial (d : Fin n → ℕ) : Continuous (walkMonomial d) := by
  unfold walkMonomial
  fun_prop

theorem walkMonomial_orthogonal (d e : Fin n → ℕ) :
    ∫ x, walkMonomial d x * conj (walkMonomial e x) ∂torus n = if d = e then 1 else 0 := by
  simp only [walkMonomial,map_prod,← prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod (fun i t => step t ^ d i * conj (step t ^ e i))]
  simp only [orthogonal]
  by_cases h : d = e
  · simp [h]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem walk_parseval (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ) :
    (∫ x, ‖∑ d ∈ s, (c d : ℂ) * walkMonomial d x‖ ^ 2 ∂torus n) = ∑ d ∈ s, c d ^ 2 := by
  apply Complex.ofReal_injective
  simp only [← integral_complex_ofReal,Complex.ofReal_sum,Complex.ofReal_pow,
    ← Complex.mul_conj',map_sum,map_mul,mul_sum,sum_mul]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun e he => ?_
    rw [integral_finsetSum]
    · simp only [mul_mul_mul_comm (c _ : ℂ) _ (c e : ℂ),integral_const_mul,
        walkMonomial_orthogonal, Complex.conj_ofReal, mul_ite, mul_one,mul_zero,sum_ite_eq',
        ite_eq_left he,pow_two]
    exact fun _ _ => int_torus (by fun_prop)
  exact fun _ _ => int_torus (by fun_prop)

theorem rawMoment_eq_sum (n m : ℕ) :
    rawMoment n m =
      ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, (Nat.multinomial univ d : ℝ)^2 := by
  have h : ∀ x : Angles n, height x ^ m = ‖walk x ^ m‖^2 := by
    intro x
    rw [height,norm_pow,←pow_mul,←pow_mul,mul_comm]
  simp only [rawMoment,h,walk,Finset.sum_pow_eq_sum_piAntidiag]
  simpa only [walkMonomial,Complex.ofReal_natCast] using
    walk_parseval ((univ : Finset (Fin n)).piAntidiag m) (fun d => (Nat.multinomial univ d : ℝ))

theorem moment_eq_raw (n m : ℕ) : moment n m = rawMoment n m / (n:ℝ)^(2*m) := by
  simp only [moment,scaled,div_pow,integral_div,rawMoment,pow_mul]

theorem moment_eq_kernel (n m : ℕ) :
    moment n m = ∑ d ∈ (univ : Finset (Fin n)).piAntidiag m, kernel m d := by
  simp only [moment_eq_raw,rawMoment_eq_sum,sum_div,kernel]

theorem rawMoment_le (n m : ℕ) : rawMoment n m ≤ (m.factorial : ℝ) * (n:ℝ)^m := by
  have hs := Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin n)) (fun _ => (1:ℝ)) m
  simp at hs
  rw [rawMoment_eq_sum,hs,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h := Nat.multinomial_spec univ d
  rw [(mem_piAntidiag.mp hd).1] at h
  have hp : 0 < ∏ i, (d i).factorial := prod_pos (fun _ _ => Nat.factorial_pos _)
  have hle : Nat.multinomial univ d ≤ m.factorial := h ▸ Nat.le_mul_of_pos_left _ hp
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)

theorem moment_factorial (n m : ℕ) : moment n m ≤ (m.factorial : ℝ) / (n:ℝ)^m := by
  rw [moment_eq_raw,show 2*m = m+m by omega,pow_add]
  by_cases hn : (n:ℝ)^m = 0
  · simp [hn]
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hn))]
  exact rawMoment_le _ _

theorem walk_succ_integral (n : ℕ) (F : ℂ → ℝ) (hc : Continuous F) :
    (∫ x, F (walk x) ∂torus (n+1)) = ∫ x, ∫ t, F (step t + walk x) ∂angular ∂torus n := by
  let G : Phase × Angles n → ℝ := fun p => F (step p.1 + walk p.2)
  have hG : Continuous G := by unfold G; fun_prop
  refine Eq.trans ?_ (integral_prod_symm G
    (hG.integrable_of_hasCompactSupport (.of_compactSpace _)))
  refine Eq.trans ?_ ((measurePreserving_piFinSuccAbove (fun _ => angular) (0:Fin (n+1))).integral_comp' G)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change F (walk x) = F (step (x 0) + walk (omitStep 0 x))
  rw [walk,Fin.sum_univ_succAbove _ 0]; rfl

theorem rawMoment_succ (n m : ℕ) :
    rawMoment (n+1) m = ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * rawMoment n k := by
  let F := fun z : ℂ => ‖z‖^(2*m)
  have h : rawMoment (n+1) m = ∫ x, F (walk x) ∂torus (n+1) := by
    simp only [rawMoment,height,F,pow_mul]
  rw [h,walk_succ_integral n F (by unfold F; fun_prop),← sum_range_reflect]
  have ht : ∀ x : Angles n, (∫ t, F (step t + walk x) ∂angular) =
      ∑ k ∈ range (m+1), (m.choose k : ℝ)^2 * height x ^ (m-k) := by
    intro x
    simpa only [F,mul_one,norm_one,one_pow,height,pow_mul] using rotated m 1 (walk x)
  simp_rw [ht]
  rw [integral_finsetSum _ (fun _ _ => int_torus (by fun_prop))]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  rw [Nat.add_sub_cancel,Nat.choose_symm hk',integral_const_mul]; rfl

end MirrorPeriods.Sunset

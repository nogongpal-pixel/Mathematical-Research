module

public import MirrorPeriods.SunsetExtra.AmbientHarmonic

/-!
# Product expansions and their multinomial coefficients
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open Finset MeasureTheory Filter
open scoped Topology


variable {n : ℕ}

theorem lattice_sum {f : Fin n → ℕ → ℂ} {a : Fin n → ℂ} (hf : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun d : Fin n → ℕ => ∏ i, f i (d i)) (∏ i, a i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
  have ht := ih (f := fun i => f i.succ) (a := fun i => a i.succ) (fun i => hf i.succ)
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff, Fin.prod_univ_succ]
  have hm := (hf 0).mul ht ((hf 0).summable.norm.mul_norm ht.summable.norm).of_norm
  refine hm.congr_fun (fun d => ?_)
  simp [Fin.prod_univ_succ, Fin.consEquiv_apply]

theorem diagonal_sum {f : (Fin n → ℕ) → ℂ} {a : ℂ} (hf : HasSum f a) :
    HasSum (fun m => ∑ d ∈ univ.piAntidiag m, f d) a := by
  let degree (d : Fin n → ℕ) := ∑ i, d i
  have he (m : ℕ) : degree ⁻¹' {m} = ↑((univ : Finset (Fin n)).piAntidiag m) := by
    ext d
    simp [degree, mem_piAntidiag]
  refine (hf.tsum_fiberwise degree).congr_fun (fun m => ?_)
  rw [he]
  exact (Finset.tsum_subtype' (univ.piAntidiag m) f).symm

def bProduct (n j : ℕ) (t : ℂ) :=
  ∏ i : Fin n, besselSeries (decide (i.val < j)) (t / (n:ℂ)^2)

def bProductCoeff (n j m : ℕ) : ℂ := (weightedMoment n m j:ℂ) / (m.factorial:ℂ)^2

theorem product_coeff_eq {m : ℕ} (j : ℕ) (t : ℂ) {d : Fin n → ℕ}
    (hd : d ∈ univ.piAntidiag m) :
    (∏ i, bCoeff (decide (i.val < j)) (d i) * (t / (n:ℂ)^2)^(d i)) =
      ((kernel m d * hWord j d:ℝ):ℂ) / (m.factorial:ℂ)^2 * t^m := by
  have he := (mem_piAntidiag.mp hd).1
  have hf : (∏ i, ((d i).factorial:ℂ)) * (Nat.multinomial univ d:ℂ) = (m.factorial:ℂ) := by
    have h := Nat.multinomial_spec univ d
    rw [he] at h
    exact_mod_cast h
  have hw : ∏ i, (bWeight (decide (i.val < j)) (d i):ℂ) = (hWord j d:ℂ) := by
    simp [bWeight, hWord, Complex.ofReal_prod]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, he]
  simp only [bCoeff, prod_div_distrib, prod_pow, hw, kernel, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, div_pow, pow_mul]
  have hpos : ∏ i, ((d i).factorial:ℂ) ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [(eq_div_iff_mul_eq hpos).mpr ((mul_comm _ _).trans hf)]
  field_simp

theorem bProduct_sum (n j : ℕ) (t : ℂ) :
    HasSum (fun m => bProductCoeff n j m * t^m) (bProduct n j t) := by
  have h := lattice_sum fun i : Fin n => bessel_hasSum (decide (i.val < j)) (t/(n:ℂ)^2)
  refine (diagonal_sum h).congr_fun (fun m => ?_)
  simp only [bProductCoeff, weightedMoment, Complex.ofReal_sum, sum_div, sum_mul]
  exact sum_congr rfl fun _ hd => (product_coeff_eq j t hd).symm

theorem bProduct_analytic (n j : ℕ) (t : ℂ) : AnalyticAt ℂ (bProduct n j) t := by
  refine Finset.analyticAt_fun_prod _ (fun i _ => ?_)
  exact (bessel_analytic _ _).comp (analyticAt_id.div_const)

theorem bProduct_eq {j : ℕ} (hj : j ≤ n) (t : ℂ) :
    bProduct n j t =
      besselI (t / (n:ℂ)^2) ^ (n-j) * besselS (t / (n:ℂ)^2) ^ j := by
  have h (i : Fin n) : besselSeries (decide (i.val < j)) (t / (n:ℂ)^2) =
      if i.val < j then besselS (t / (n:ℂ)^2) else besselI (t / (n:ℂ)^2) := by
    by_cases hi : i.val < j <;> simp [hi, besselI, besselS]
  simp only [bProduct, h, prod_ite, prod_const, prefix_card hj]
  have hc := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => i.val < j)
  rw [prefix_card hj, card_univ, Fintype.card_fin] at hc
  rw [mul_comm, Nat.sub_eq_of_eq_add (hc.symm.trans (add_comm _ _))]

theorem weightedMoment_nn (n m j : ℕ) : 0 ≤ weightedMoment n m j := by
  refine sum_nonneg (fun d _ => mul_nonneg (by unfold kernel; positivity) ?_)
  refine prod_nonneg (fun i _ => ?_)
  split <;> simp [hNumber_nn]

theorem bProductCoeff_norm (n j m : ℕ) : (‖bProductCoeff n j m‖:ℂ) = bProductCoeff n j m := by
  rw [bProductCoeff, norm_div, Complex.norm_real, Real.norm_of_nonneg (weightedMoment_nn _ _ _),
    norm_pow, Complex.norm_natCast]
  simp

theorem bProduct_norm_sum (n j : ℕ) (t : ℂ) :
    HasSum (fun m => ‖bProductCoeff n j m * t^m‖) ‖bProduct n j ‖t‖‖ := by
  have he : HasSum (fun m => ((‖bProductCoeff n j m * t^m‖:ℝ):ℂ))
      (bProduct n j ‖t‖) := by
    refine (bProduct_sum n j ‖t‖).congr_fun fun m => ?_
    rw [norm_mul, norm_pow, Complex.ofReal_mul, Complex.ofReal_pow, bProductCoeff_norm]
  convert! (bProduct_sum n j t).summable.norm.hasSum using 1
  rw [← he.tsum_eq, ← Complex.ofReal_tsum, Complex.norm_real]
  exact Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)

end MirrorPeriods.Sunset
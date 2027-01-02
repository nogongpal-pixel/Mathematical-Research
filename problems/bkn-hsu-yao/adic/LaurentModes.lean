/-
Model ID: GPT-6 (exact ID unavailable)
Bilateral Laurent series on a punctured disc. Haar extraction
on the unit circle proves a lower support bound for a rational
Mellin transform and a two-sided bound for Laurent polynomials.
-/
import Unitary
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Filter Topology TopologicalSpace Metric
namespace BKN.Modes

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

def window : PositiveCompacts Circle :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

abbrev du := Measure.haarMeasure window
local instance : IsProbabilityMeasure du := ⟨Measure.haarMeasure_self (K₀ := window)⟩

open Polynomial in
lemma exponent {n : ℕ} (h : ∀ u : Circle, (u:ℂ) ^ n = 1) : n = 0 := by
  have hi := (Locality.infiniteArc isOpen_univ (Set.mem_univ (1:Circle))).image Circle.coe_injective.injOn
  have e : (X:Polynomial ℂ)^n = 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ hi
    rintro z ⟨u,_,rfl⟩
    exact (eval_pow n).trans ((congrArg (· ^ n) eval_X).trans ((h u).trans eval_one.symm))
  have d := congrArg Polynomial.natDegree e
  simpa using d

lemma exponent_int {n : ℤ} (h : ∀ u : Circle, (u:ℂ) ^ n = 1) : n = 0 := by
  cases n
  · rename_i m
    exact congrArg Int.ofNat (exponent (n := m) (fun u => (zpow_natCast _ m).symm.trans (h u)))
  rename_i m
  have e := exponent (n := m+1) fun u => inv_eq_one.mp ((zpow_negSucc (u:ℂ) m).symm.trans (h u))
  exact False.elim (Nat.succ_ne_zero m e)

theorem orthogonal {k : ℤ} (hk : k ≠ 0) : (∫ u : Circle, (u:ℂ) ^ k ∂du) = 0 := by
  by_contra hn
  apply hk
  apply exponent_int
  intro v
  have e := integral_mul_left_eq_self (μ := du) (fun u : Circle => (u:ℂ) ^ k) v
  simp only [Circle.coe_mul,mul_zpow,integral_const_mul] at e
  exact mul_right_cancel₀ hn (e.trans (one_mul _).symm)

def point (r : ℂ) (u : Circle) : ℂ := r * (u:ℂ)

lemma nz {r : ℂ} (hr : r ≠ 0) (u : Circle) : point r u ≠ 0 :=
  mul_ne_zero hr (Circle.coe_ne_zero u)

lemma size (r : ℂ) (u : Circle) : ‖point r u‖ = ‖r‖ :=
  (norm_mul r (u:ℂ)).trans ((congrArg (‖r‖ * ·) (Circle.norm_coe u)).trans (mul_one _))

lemma cont {r : ℂ} (hr : r ≠ 0) (k : ℤ) :
    Continuous (fun u : Circle => point r u ^ k) :=
  (continuous_const.mul (continuous_subtype_val : Continuous (fun u : Circle => (u:ℂ)))).zpow₀ k
    fun u => Or.inl (nz hr u)

theorem zero {k : ℤ} (hk : k ≠ 0) (r : ℂ) (a : ℂ) :
    (∫ u, a * point r u ^ k ∂du) = 0 := by
  simp only [point, mul_zpow, integral_const_mul, orthogonal hk,mul_zero]

theorem average (c : ℤ → ℂ) {r : ℂ} (hr : r ≠ 0) (j : ℤ)
    (g : Circle → ℂ) (h : ∀ u, HasSum (fun n => c n * point r u ^ (n-j)) (g u)) :
    (∫ u, g u ∂du) = c j := by
  let b := fun (n : ℤ) (_ : Circle) => ‖c n * point r 1 ^ (n-j)‖
  have hm (n : ℤ) : AEStronglyMeasurable (fun u : Circle => c n * point r u ^ (n-j)) du := (continuous_const.mul (cont hr _)).aestronglyMeasurable
  have bound (n : ℤ) : ∀ᵐ u ∂du, ‖c n * point r u ^ (n-j)‖ ≤ b n u := by
    exact Eventually.of_forall (fun u => by simp only [b,norm_mul,norm_zpow,size,le_refl])
  have summ : ∀ᵐ u ∂du, Summable (fun n => b n u) := Eventually.of_forall fun _ => (h 1).summable.norm
  have integ : Integrable (fun u => ∑' n, b n u) du := integrable_const (μ := du) (∑' n, b n 1)
  have e := hasSum_integral_of_dominated_convergence b hm bound summ integ (Eventually.of_forall h)
  rw [← e.tsum_eq, tsum_eq_single j (fun n hn => zero (sub_ne_zero.mpr hn) r (c n))]
  simp only [sub_self,zpow_zero,mul_one,integral_const,measureReal_univ_eq_one,one_smul]

lemma circles {P : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), P z) :
    ∀ᶠ r in 𝓝[≠] (0:ℂ), ∀ u : Circle, P (point r u) := by
  obtain ⟨ε,hε,hp⟩ := Metric.mem_nhdsWithin_iff.mp h
  apply Metric.mem_nhdsWithin_iff.mpr
  refine ⟨ε,hε,fun r hr u => hp ⟨?_,nz hr.2 u⟩⟩
  simpa only [mem_ball, dist_zero_right, size] using hr.1

def Expansion (c : ℤ → ℂ) (N : ℕ) (D P : Polynomial ℂ) :=
  ∀ᶠ z : ℂ in 𝓝[≠] 0, ∃ y, HasSum (fun n => c n * z ^ n) y ∧ z^N * D.eval z * y = P.eval z

variable {c : ℤ → ℂ} {N : ℕ} {D P : Polynomial ℂ}

theorem recover (hd : D.eval 0 ≠ 0) (h : Expansion c N D P) (j : ℤ) :
    ∀ᶠ r : ℂ in 𝓝[≠] 0, (∫ u, P.eval (point r u) / D.eval (point r u) *
      point r u ^ (-(j+N)) ∂du) = c j := by
  have e : ∀ᶠ z in 𝓝[≠] (0:ℂ), D.eval z ≠ 0 :=
    (D.continuous.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  filter_upwards [circles h, circles e, eventually_mem_nhdsWithin] with r hr he hn
  apply average c hn j
  intro u
  obtain ⟨y,hy,eq⟩ := hr u
  have hz := nz (Set.mem_compl_singleton_iff.mp hn) u
  have mul : P.eval (point r u) / D.eval (point r u) * point r u ^ (-(j + N)) = y * point r u ^ (-j) := by
    rw [← eq, mul_right_comm, mul_div_cancel_right₀ _ (he u),mul_comm (_ ^ N) y, mul_assoc,← zpow_natCast, ← zpow_add₀ hz, show (N:ℤ) + -(j+N) = -j by omega]
  rw [mul]
  refine (hy.mul_right (point r u ^ (-j))).congr_fun fun n => ?_
  rw [sub_eq_add_neg,zpow_add₀ hz,mul_assoc]

theorem lower (hd : D.eval 0 ≠ 0) (h : Expansion c N D P)
    {j : ℤ} (hj : j < -(N:ℤ)) : c j = 0 := by
  let k := -(j + N)
  have hk : 0 < k := by omega
  let g := fun z : ℂ => P.eval z / D.eval z * z ^ k
  have cont₀ : ContinuousAt g 0 := (P.continuous.continuousAt.div D.continuous.continuousAt hd).mul (continuousAt_id.zpow₀ k (Or.inr hk.le))
  have g0 : g 0 = 0 := by
    rw [show g 0 = P.eval 0 / D.eval 0 * (0:ℂ)^k by rfl, zero_zpow _ hk.ne',mul_zero]
  by_contra ne
  have hp := norm_pos_iff.mpr ne
  have small : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖g z‖ < ‖c j‖ / 2 := (cont₀.norm.eventually (gt_mem_nhds (show ‖g 0‖ < ‖c j‖ / 2 by simpa only [g0,norm_zero] using half_pos hp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,he⟩ := ((circles small).and (recover hd h j)).exists
  have eq : (∫ u, g (point r u) ∂du) = c j := he
  have le := norm_integral_le_of_norm_le_const (μ := du) (f := fun u => g (point r u)) (Eventually.of_forall fun u => (hr u).le)
  rw [eq, measureReal_univ_eq_one, mul_one] at le
  exact (half_lt_self hp).not_ge le

theorem upper (h : Expansion c N 1 P) {j : ℤ} (hj : (P.natDegree:ℤ) < j + N) :
    c j = 0 := by
  have e := recover (D := 1) (by simp) h j
  obtain ⟨r,he,hn⟩ := (e.and (show ∀ᶠ r : ℂ in 𝓝[≠] 0, r ≠ 0 from eventually_mem_nhdsWithin)).exists
  let term := fun (n : ℕ) (u : Circle) => P.coeff n * point r u ^ ((n:ℤ) + -(j+N))
  let s := Finset.range (P.natDegree+1)
  have eq : (fun u => P.eval (point r u) / (1 : Polynomial ℂ).eval (point r u) * point r u ^ (-(j+N))) = (fun u => ∑ n ∈ s, term n u) := by
    funext u
    simp only [Polynomial.eval_one, div_one, Polynomial.eval_eq_sum_range (p := P), Finset.sum_mul, s,term,zpow_add₀ (nz hn u),zpow_natCast,mul_assoc]
  have hi (n : ℕ) (_ : n ∈ s) : Integrable (term n) du := (continuous_const.mul (cont hn _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← he,eq,integral_finset_sum s hi]
  refine Finset.sum_eq_zero fun n hn => zero ?_ r (P.coeff n)
  have lt := Finset.mem_range.mp hn
  omega

end BKN.Modes
#print axioms BKN.Modes.recover
#print axioms BKN.Modes.lower
#print axioms BKN.Modes.upper

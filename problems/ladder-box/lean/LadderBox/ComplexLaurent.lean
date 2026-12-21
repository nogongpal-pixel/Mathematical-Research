import LadderBox.Fourth
import LadderBox.BoxStrip

/-!
# From a one-sided estimate to a complex Laurent expansion

A holomorphic germ with a real positive-axis bound of order n vanishes
to complex order at least n. Applying this fact to the pole-removed
Schwinger integral gives an analytic remainder in a full neighborhood of
zero and an identity on the part of that neighborhood in the original strip.
-/

noncomputable section
namespace LadderBox.Ordered
open Filter Asymptotics OrderedGaps
open scoped Topology

/-- The real-axis bound forces successive analytic divided differences
to vanish at the origin. No complex-sector estimate is required. -/
theorem factor_of_real_bound {f : ℂ → ℂ} {n : ℕ} (hf : AnalyticAt ℂ f 0)
    (h : (fun t : ℝ => f t) =O[𝓝[>] 0] (fun t => t^n)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ z : ℂ, f z = z^n * g z := by
  induction n generalizing f with
  | zero => exact ⟨f, hf, fun _ => by simp⟩
  | succ n ih =>
    have ht : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝 0) :=
      (Complex.ofReal_zero ▸ Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun t : ℝ => t^(n+1)) (𝓝[>] 0) (𝓝 0) := by
      have hd : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_pow (Nat.succ_ne_zero n)] using hd.pow (n+1)
    have hz : f 0 = 0 :=
      tendsto_nhds_unique (hf.continuousAt.tendsto.comp ht) (h.trans_tendsto hp)
    have he (z : ℂ) : f z = z * dslope f 0 z := by rw [mul_slope, hz, sub_zero]
    have hb : (fun t : ℝ => dslope f 0 t) =O[𝓝[>] 0] (fun t => t^n) := by
      obtain ⟨C, -, hc⟩ := h.exists_pos
      refine IsBigO.of_bound C ?_
      filter_upwards [hc.bound, self_mem_nhdsWithin] with t hct ht'
      change 0 < t at ht'
      rw [he, norm_mul, Complex.norm_real, pow_succ', norm_mul, mul_left_comm C] at hct
      exact le_of_mul_le_mul_left hct (norm_pos_iff.mpr ht'.ne')
    obtain ⟨g,hg,hfg⟩ := ih (analytic_slope_zero hf) hb
    exact ⟨g,hg,fun z => by rw [he, hfg, pow_succ', mul_assoc]⟩

/-- Polynomial for the regular part, in the variable q = -ε. -/
def cubicPolynomial (N : ℕ) (x c : ℝ) (z : ℂ) :=
  (besselC N : ℂ) * (1 - z * N * tieMass N * Real.log x +
    z^2 * coefficientTwo N + z^3 * c)

theorem cubicPolynomial_real (N : ℕ) (x c q : ℝ) :
    cubicPolynomial N x c q = ((besselC N * (throughTwo N x q + q^3*c) : ℝ) : ℂ) := by
  simp only [cubicPolynomial, throughTwo, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_natCast]

/-- An estimate of the real Schwinger integral determines the complex
Laurent expansion on the right half-disk of the convergence strip. -/
theorem complex_laurent (n : ℕ) {x c : ℝ} (hx : 0 < x) (hc : cubicEstimate n x c) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.re}] 0, z^(2*(n+1)) * complexBox n x z =
        (besselC (n+1) : ℂ) *
          (1 - z * ((n+1 : ℕ) : ℂ) * tieMass (n+1) * Real.log x +
            z^2 * coefficientTwo (n+1) + z^3 * c) + z^4 * g z := by
  obtain ⟨G, hG, he⟩ := complexBox_continuation n hx
  have hp : AnalyticAt ℂ (cubicPolynomial (n+1) x c) 0 :=
    (show Differentiable ℂ (cubicPolynomial (n+1) x c) by unfold cubicPolynomial; fun_prop).analyticAt 0
  let f := fun z => G z - cubicPolynomial (n+1) x c z
  have ha : AnalyticAt ℂ f 0 := hG.sub hp
  have ht : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝[{z : ℂ | 0 < z.re}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    · exact self_mem_nhdsWithin
  have hb : (fun t : ℝ => f t) =O[𝓝[>] 0] (fun t => t^4) := by
    have ht' : (fun q : ℝ => ‖q ^ (2*(n+1)) * box n x q -
        besselC (n+1) * (throughTwo (n+1) x q + q^3*c)‖)
        =O[𝓝[>] 0] (fun q => q^4) := IsBigO.norm_left hc
    apply IsBigO.of_norm_left
    refine ht'.congr' ?_ EventuallyEq.rfl
    filter_upwards [ht.eventually he] with q hq
    simp only [f, ← hq, complexBox_real n hx, cubicPolynomial_real, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real]
  obtain ⟨g,hg,hf⟩ := factor_of_real_bound ha hb
  refine ⟨g,hg,he.mono fun z hz => ?_⟩
  rw [hz, ← hf]
  exact (add_sub_cancel _ _).symm

end LadderBox.Ordered
end

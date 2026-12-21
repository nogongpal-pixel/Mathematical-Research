import LadderBox.Reduction
import LadderBox.Partition
import LadderBox.LogPieceTransfer
import LadderBox.LogCoreSector
import LadderBox.GapMass
import LadderBox.GapSubstitution

/-! # Integrating an ordered logarithmic sector -/
noncomputable section
namespace LadderBox.Ordered
open OrderedGaps MeasureTheory Finset Filter Asymptotics
open scoped Topology
variable {n : ℕ} {x q : ℝ}

def scaledGapFn (c : Counts n) (x q : ℝ) (z : Reindexed n) : ℂ :=
  ((∏ a, gapToCube q z.2 a : ℝ) : ℂ) *
    raw (n+1) c.1 c.2 x q (z.1, gapToCube q z.2)

/-- The pointwise change of the integrand is sufficient for transport
of absolute convergence and of the value, with every scale restored. -/
theorem piece_transport (c : Counts n) (hc : c.1 ≤ c.2)
    (hx : 0 < x) (hq : 0 < q) (hs : 2 * ((n+1 : ℕ) : ℝ) * q < 1) :
    IntegrableOn (logCore x q) (logPiece c) ∧
    slice n x q c = expectedSlice (n+1) c.1 c.2 x q := by
  have hk : c.1.val ≤ n+1 := Nat.le_of_lt_succ c.1.isLt
  have hp : c.2.val ≤ n+1 := Nat.le_of_lt_succ c.2.isLt
  have ht : Integrable (scaledGapFn c x q) (gapMeasure n) :=
    (integrable_gapToCube_prod_iff hq (raw (n+1) c.1 c.2 x q)).mpr
      (fullSector_integrable hc hp hx hq hs)
  have hpos : 0 < outside (n+1) x q := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)
  have htr := logPiece_transfer c hpos.ne' (logCore x q)
    (fun z => tilt (n+1) c.1 x q * scaledGapFn c x q z) (fun t g ht' hg => by
      have he := logCore_sector hc hp hx ht' hg hq
      simp only [outside, Nat.cast_add, Nat.cast_one, scaledGapFn, raw]
      exact he.trans (by rw [mul_assoc, mul_comm _ (↑(∏ a, gapValue g q a) : ℂ)]; rfl))
  refine ⟨htr.1.mpr (ht.const_mul _), htr.2.trans ?_⟩
  rw [integral_const_mul, slice_prefactor hc (besselC_choose_mul_prod_gapRate hk hp),
    mul_assoc]
  exact congrArg (tilt (n+1) c.1 x q * ·)
    (integral_gapToCube_prod hq (raw (n+1) c.1 c.2 x q))

theorem all_pieces (c : Counts n)
    (hx : 0 < x) (hq : 0 < q) (hs : 2 * ((n+1 : ℕ) : ℝ) * q < 1) :
    IntegrableOn (logCore x q) (logPiece c) ∧
    slice n x q c = expectedSlice (n+1) c.1 c.2 x q :=
  (le_total c.1 c.2).elim (fun hc => piece_transport c hc hx hq hs) fun hc =>
    have h := piece_transport c.swap hc hx hq hs
    ⟨(logPiece_integrable_swap x q c).mpr h.1, by
      rw [slice, logPiece_integral_swap, expectedSlice_swap]
      exact h.2⟩

theorem box_integrable (n : ℕ) (hx : 0 < x) (hq : 0 < q)
    (hs : 2 * ((n+1 : ℕ) : ℝ) * q < 1) :
    IntegrableOn (schwinger x q) (positive n) :=
  (logSector_integrable_iff n hx hq).mpr fun c => (all_pieces c hx hq hs).1

theorem box_fullNormalized (n : ℕ) (hx : 0 < x) (hq : 0 < q)
    (hs : 2 * ((n+1 : ℕ) : ℝ) * q < 1) :
    ((q ^ (2*(n+1)) * box n x q : ℝ) : ℂ) =
      (besselC (n+1) : ℂ) * fullNormalized (n+1) x q :=
  box_by_slices hx hq (fun c => (all_pieces c hx hq hs).1)
    (fun c => (all_pieces c hx hq hs).2)

theorem box_fullNormalized_near (n : ℕ) (hx : 0 < x) :
    (fun q : ℝ => ((q ^ (2*(n+1)) * box n x q : ℝ) : ℂ)) =ᶠ[𝓝[>] 0]
    (fun q => (besselC (n+1) : ℂ) * fullNormalized (n+1) x q) :=
  have hq : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hs : ∀ᶠ u : ℝ in 𝓝[>] 0, 2 * ((n+1 : ℕ) : ℝ) * u < 1 :=
    ((show ContinuousAt (fun u => 2 * ((n+1 : ℕ) : ℝ) * u) (0 : ℝ) by
      fun_prop).tendsto.eventually_lt_const (by simp)).filter_mono nhdsWithin_le_nhds
  (hq.and hs).mono fun _ h => box_fullNormalized n hx h.1 h.2

/-- ε is the dimensional regulator. The real Schwinger integral is taken at
q = -ε > 0. The chain in box n has N = n+1 sites. -/
def regularBox (n : ℕ) (x ε : ℝ) := ε ^ (2*(n+1)) * box n x (-ε)

theorem regularBox_eq (n : ℕ) (hx : 0 < x) :
    (fun ε : ℝ => (regularBox n x ε : ℂ)) =ᶠ[𝓝[<] 0] poleRemoved (n+1) x :=
  have ht : Tendsto (fun ε : ℝ => -ε) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa only [neg_zero] using (tendsto_neg_nhdsLT (a := (0 : ℝ)))
  (ht.eventually (box_fullNormalized_near n hx)).mono fun ε hε => by
    simpa only [regularBox, poleRemoved, (even_two.mul_right (n+1)).neg_pow] using hε

theorem regularBox_continuation (n : ℕ) (hx : 0 < x) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (fun ε : ℝ => (regularBox n x ε : ℂ)) =ᶠ[𝓝[<] 0] fun ε => F ε :=
  (poleRemoved_continuation (n+1) hx).imp fun _ h =>
    ⟨h.1, (regularBox_eq n hx).trans h.2⟩

/-- (A.3) and (A.4) for the original Schwinger integral at every positive
loop count N = n+1. In particular, this is an asymptotic statement about
a convergent integral on the negative real side of ε = 0. -/
theorem first_two_coefficients (n : ℕ) (hx : 0 < x) :
    let N := n+1
    (fun ε : ℝ => ε ^ (2*N) * box n x (-ε) -
      (4^N / (N.factorial : ℝ)^2 + ε*N*((2*N).factorial / (N.factorial : ℝ)^4) *
        Real.log x)) =O[𝓝[<] 0] fun ε => ε^2 :=
  have h := (poleRemoved_factorials (n+1) hx).congr'
    ((regularBox_eq n hx).symm.mono fun _ h => congrArg (· - _) h) EventuallyEq.rfl
  IsBigO.of_norm_left <| by
    simpa only [regularBox, ← Complex.ofReal_sub, Complex.norm_real] using h.norm_left

/-- Cubic expansion with the boundary terms left as the finite sum
of derivatives of explicit one- and two-gap integrals. -/
theorem box_cubic (n : ℕ) (hx : 0 < x) :
    let N := n+1
    (fun q : ℝ => ((q ^ (2*N) * box n x q : ℝ) : ℂ) -
      (besselC N : ℂ) * ((bulkPolynomial N (Real.log x) q : ℂ) + meanJet N x q))
       =O[𝓝[>] 0] (fun q => q^4) :=
  ((fullNormalized_cubic (n+1) hx).const_mul_left (besselC (n+1) : ℂ)).congr'
    ((box_fullNormalized_near n hx).symm.mono fun _ h => (mul_sub _ _ _).trans (congrArg (· - _) h)) EventuallyEq.rfl

end LadderBox.Ordered
end

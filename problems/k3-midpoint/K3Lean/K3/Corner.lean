import K3.Harmonic
import K3.LogField
import K3.LogAsymptotic
import K3.FieldEstimate

/-! The singularity of the actual limiting potential. Subtracting the
logarithmic field cancels the Neumann datum, including the origin. -/
noncomputable section
open Set Filter
open scoped Topology
namespace K3.Partial
open Complex

def regular (z : ℂ) := Rectangular.field normal S z - LogField.L z

def side : Set ℂ := Ico 0 (1/8) ×ℂ Ioo (-width) width
def interior : Set ℂ := Ioo (0:ℝ) (1/8) ×ℂ Ioo (-width) width
def rectangle : Set ℂ := Ioo (-(1/8):ℝ) (1/8) ×ℂ Ioo (-width) width

theorem regular_cont : ContinuousOn regular side := by
  let h := fun z : ℂ => (z.re,z.im)
  have hc : ContinuousOn h side := (continuous_re.prodMk continuous_im).continuousOn
  have hm : MapsTo h side (Partial.I ×ˢ band width) := fun _ hz =>
    ⟨Ico_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hf : ContinuousOn (Rectangular.field normal S) side :=
    (continuous_ofReal.comp_continuousOn (normal_cont.comp hc hm)).add
      ((continuous_ofReal.comp_continuousOn (S_cont.comp hc hm)).mul continuousOn_const)
  exact hf.sub (LogField.cont.mono fun _ hz => hz.1.1)

theorem regular_diff : DifferentiableOn ℂ regular interior := by
  intro z hz
  exact ((complex_gradient hz.1 hz.2).sub (LogField.holomorphic hz.1.1)).differentiableWithinAt

theorem regular_trace (z : ℂ) (hz : z ∈ side) (h0 : z.re = 0) : (regular z).re = 0 := by
  have ez : (LogField.L z).re = |z.im| := by
    have h : (z.im:ℂ)*Complex.I = z := by
      apply Complex.ext <;> simp [h0]
    exact (congrArg (fun w => (LogField.L w).re) h.symm).trans (LogField.axis z.im)
  rw [regular,sub_re,Rectangular.field_re,ez,h0,normal,Chart.kink (valid I_zero _),
    solve I_zero (Ioo_subset_Icc_self hz.2),sub_self]

theorem continuation : ∃ G : ℂ → ℂ, DifferentiableOn ℂ G rectangle ∧ ∀ z ∈ side, G z = regular z :=
  Rectangular.schwarz (by norm_num : (0:ℝ) < 1/8) regular_cont regular_diff regular_trace

theorem normal_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      |normal u 0 - (-(2/Real.pi) * u * Real.log u)| ≤ C * u := by
  obtain ⟨G,hd,he⟩ := continuation
  have hmid : (0:ℝ) ∈ Ioo (-width) width := ⟨neg_neg_of_pos width_pos,width_pos⟩
  have h0 : (0:ℂ) ∈ side := ⟨⟨le_rfl,by norm_num⟩,hmid⟩
  have hi : (0:ℂ) ∈ rectangle := ⟨by norm_num,hmid⟩
  have ho : IsOpen rectangle := isOpen_Ioo.reProdIm isOpen_Ioo
  apply real_error (hd.differentiableAt (ho.mem_nhds hi))
  · rw [he _ h0, regular_trace _ h0 (by simp)]
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with u hu
  have hm : (u:ℂ) ∈ side := ⟨⟨hu.1.le,hu.2⟩,by simpa using hmid⟩
  rw [he _ hm, regular,sub_re,Rectangular.field_re,ofReal_re,ofReal_im,LogField.real_axis u hu.1]

theorem normal_log_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ u in 𝓝[>] (0:ℝ),
      |W u 0 - W 0 0 - (-(1/Real.pi)*u^2*Real.log u)| ≤ B*u^2 :=
  LogAsymptotic.bound axis_continuous axis_derivative normal_error

theorem normal_log_limit :
    Tendsto (fun u => (W u 0-W 0 0)/(u^2*Real.log u))
      (𝓝[>] 0) (𝓝 (-(1/Real.pi))) :=
  LogAsymptotic.limit axis_continuous axis_derivative normal_error

end K3.Partial

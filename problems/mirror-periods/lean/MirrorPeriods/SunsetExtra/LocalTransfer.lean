module

public import MirrorPeriods.SunsetExtra.LocalTip

/-!
# Transfer for the diagonal descendants
-/

@[expose] public section
noncomputable section
namespace MirrorPeriods.Sunset

open MeasureTheory Filter
open scoped Topology

open Finset
variable {n j : ℕ} {B : ℕ → ℕ → ℝ} {A : ℕ → ℂ → ℂ} {L : ℕ → ℝ}
  {c p : ℝ} {f g : ℂ → ℂ}

theorem WedgeOrder.sum {ι : Type*} {a : ι → ℂ → ℂ} (s : Finset ι)
    (ha : ∀ i ∈ s, WedgeOrder c (a i) p) :
    WedgeOrder c (fun v => ∑ i ∈ s, a i v) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WedgeOrder.zero c p
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (ha i (mem_insert_self _ _)).add (ih (fun j hj => ha j (mem_insert_of_mem hj)))

theorem WedgeOrder.analytic (c : ℝ) (hf : AnalyticAt ℂ f 1) :
    WedgeOrder c (fun v => f v - f 1) 1 := by
  exact WedgeOrder.analytic_comp (x := _root_.id) (y := fun _ => 1) hf
    (tendsto_id.mono_left nhdsWithin_le_nhds) tendsto_const_nhds (WedgeOrder.id c)

theorem normalInverse_order (hn : 4 ≤ n) (hr : WedgeRegular n c) :
    WedgeOrder c (fun v => normalInverse n v - 1) 1 := by
  exact ⟨2,by norm_num,by simpa using normalInverse_bound hn hr⟩

theorem jetInverse_order (hn : 4 ≤ n) (c : ℝ) :
    WedgeOrder c (fun v => jetInverse hn v - 1) 1 := by
  simpa only [jetInverse_one hn] using WedgeOrder.analytic c (jetInverse_analytic hn)

theorem local_term_order (hn : 4 ≤ n) (hr : WedgeRegular n c)
    (hf : AnalyticAt ℂ f 1) (hg : AnalyticAt ℂ g 1) :
    WedgeOrder c (fun v => f v * (g (normalInverse n v) - g (jetInverse hn v)) -
      f 1 * deriv g 1 * (normalInverse n v - jetInverse hn v)) (beta n + 1) := by
  have hd := normalInverse_jet_diff hn hr
  have h₁ := WedgeOrder.taylor hg (normalInverse_order hn hr) (jetInverse_order hn c)
    zero_lt_one hd
  have h₂ := WedgeOrder.analytic_comp hg (normalInverse_tendsto hn hr)
    ((jetInverse_order hn c).sub_tendsto zero_lt_one) hd
  apply ((h₁.const_mul (f 1)).add (h₂.mul (WedgeOrder.analytic c hf))).congr
  exact Eventually.of_forall fun v => by ring

theorem AmbientLaw.normalized_order (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hr : WedgeRegular n c) (hj : j ≤ n) :
    WedgeOrder c (fun v => normalizedLocal n A j v - leadingLocal n A L j * normalInverse n v -
      (h.localModel hn j v (jetInverse hn v) - leadingLocal n A L j * jetInverse hn v))
      (beta n + 1) := by
  let e := fun i v => eCoeff (-argument n v) i
  let d := fun i v => e i v * (h.regularLocal hn (j-i) (normalInverse n v) -
    h.regularLocal hn (j-i) (jetInverse hn v)) - e i 1 * localSlope n A L (j-i) *
      (normalInverse n v - jetInverse hn v)
  have hd : ∀ i ∈ range (j+1), WedgeOrder c (d i) (beta n+1) := by
    intro i _
    obtain ⟨ha,h₁,_⟩ := h.regularLocal_spec hn ((Nat.sub_le j i).trans hj)
    unfold d e
    rw [← h₁]
    exact local_term_order hn hr (eCoeff_analytic (argument_analytic n).neg i) ha
  apply (WedgeOrder.sum _ hd).congr
  filter_upwards [h.normalized_formula hn hr hj] with v hv
  rw [hv]
  unfold localModel leadingLocal twist
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [d,e,argument_one]
  ring

theorem AmbientLaw.normalized_coeffLimit (h : AmbientLaw n B A L)
    (hn : 4 ≤ n) (hj : j ≤ n) :
    CoeffLimit (normalizedLocal n A j) (alpha n + 1)
      (leadingLocal n A L j * -(inverseConstant n:ℂ)) := by
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  have ha := h.model_analytic hn hj (jetInverse_analytic hn) (jetInverse_one hn)
  refine (normalInverse_coeffLimit hn).transfer hr.pos (by linarith only [hr.small])
    (zero_le_one.trans (alpha_gt hn).le) (q := beta n + 1) (by linarith only [beta_transfer n])
    (h.normalized_analytic hn hr hj) (normalInverse_analytic hn hr)
    (ha.sub ((analyticAt_const (v := leadingLocal n A L j)).mul (jetInverse_analytic hn))) ?_
  exact h.normalized_order hn hr hj

/-- The leading constant expressed by the regular germ of the ambient series. -/
def descConstant (n : ℕ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (r : ℕ) :=
  -twist (-sourceLog n 1) (ambientValue n A L) r

def descScale (n a : ℕ) : ℝ := (n.factorial:ℝ) / ((n-2-a).factorial:ℝ)

/-- The diagonal series in the original target variable. -/
def diagonalDescendant (n : ℕ) (A : ℕ → ℂ → ℂ) (a : ℕ) (Q : ℂ) :=
  -(descScale n a : ℂ) * normalizedLocal n A (a+2) (Q / imageTip n)

theorem descScale_pos (n a : ℕ) : 0 < descScale n a := by
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem leadingLocal_succ (n : ℕ) (A : ℕ → ℂ → ℂ) (L : ℕ → ℝ) (r : ℕ) :
    leadingLocal n A L (r+1) = -descConstant n A L r := by
  rw [leadingLocal,descConstant,neg_neg,twist,twist,Finset.sum_range_succ,
    Nat.sub_self,show localSlope n A L 0 = 0 by simp [localSlope],mul_zero,add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := mem_range_succ_iff.mp hi
  rw [show r+1-i = r-i+1 by omega]; simp [localSlope]

theorem AmbientLaw.descConstant_one (h : AmbientLaw n B A L) (hn : 4 ≤ n) :
    descConstant n A L 1 = -ambientValue n A L 1 := by
  simp [descConstant,twist,Finset.sum_range_succ,h.ambientValue_zero hn,eCoeff_zero]

theorem AmbientLaw.local_coeffLimit (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    {a : ℕ} (ha : a ≤ n-2) :
    CoeffLimit (normalizedLocal n A (a+2)) (alpha n + 1)
      ((inverseConstant n:ℂ) * descConstant n A L (a+1)) := by
  have ht := h.normalized_coeffLimit hn (show a+2 ≤ n by omega)
  rw [show a+2 = a+1+1 by rfl,leadingLocal_succ,neg_mul_neg,mul_comm] at ht
  exact ht

theorem imageTip_div_norm {Q : ℂ} {n : ℕ} : ‖Q / imageTip n‖ = ‖Q‖ / rho n := by
  rw [norm_div,imageTip_norm]

theorem imageTip_div_closed {Q : ℂ} {n : ℕ} (hQ : Q ∈ regularTarget n) :
    Q / imageTip n ∈ closedExceptOne := by
  exact ⟨by rw [imageTip_div_norm,div_le_one (rho_pos n)]; exact hQ.1,
    fun h => hQ.2 ((div_eq_one_iff_eq (imageTip_ne n)).mp h)⟩

theorem AmbientLaw.diagonal_analytic (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    {a : ℕ} (ha : a ≤ n-2) :
    AnalyticOnNhd ℂ (diagonalDescendant n A a) (regularTarget n) := by
  intro Q hQ
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  have hf := h.normalized_analytic hn hr (show a+2 ≤ n by omega) _
    (closedExceptOne_subset hr.pos (imageTip_div_closed hQ))
  exact analyticAt_const.mul (hf.comp (f := fun z => z/imageTip n) (analyticAt_id.div_const))

theorem AmbientLaw.diagonal_coeff_relation (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    {a : ℕ} (ha : a ≤ n-2) (m : ℕ) :
    imageTip n ^ m * taylorCoeff (diagonalDescendant n A a) m =
      -(descScale n a:ℂ) * taylorCoeff (normalizedLocal n A (a+2)) m := by
  have h₀ := h.diagonal_analytic hn ha 0 (regular_of_norm (by simpa using rho_pos n))
  have he : (fun v => diagonalDescendant n A a (imageTip n * v)) =
      (fun v => -(descScale n a:ℂ) * normalizedLocal n A (a+2) v) := by
    funext v
    rw [diagonalDescendant,mul_div_cancel_left₀ _ (imageTip_ne n)]
  obtain ⟨c,hr⟩ := regular_wedge_exists hn
  have hf := h.normalized_analytic hn hr (show a+2 ≤ n by omega) 0 (zero_wedge hr.pos)
  rw [← taylorCoeff_scale h₀,he,taylorCoeff_formula,taylorCoeff_formula,
    iteratedDeriv_const_mul _ hf.contDiffAt]
  ring

/-- The signed and scaled coefficient limit, with a zero constant allowed. -/
theorem AmbientLaw.diagonal_coeffLimit (h : AmbientLaw n B A L) (hn : 4 ≤ n)
    {a : ℕ} (ha : a ≤ n-2) :
    Tendsto (fun m : ℕ => (-1:ℂ)^(m+1) * (((m:ℝ)^(alpha n+1):ℝ):ℂ) *
      (rho n:ℂ)^m * taylorCoeff (diagonalDescendant n A a) m) atTop
        (𝓝 ((descScale n a:ℂ) * (inverseConstant n:ℂ) * descConstant n A L (a+1))) := by
  have ht := h.local_coeffLimit hn ha
  unfold CoeffLimit at ht
  rw [mul_assoc]
  apply (ht.const_mul (descScale n a:ℂ)).congr'
  filter_upwards with m
  have he := h.diagonal_coeff_relation hn ha m
  rw [imageTip,neg_pow] at he
  rw [pow_succ]
  linear_combination (((m:ℝ)^(alpha n+1):ℝ):ℂ) * he

end MirrorPeriods.Sunset

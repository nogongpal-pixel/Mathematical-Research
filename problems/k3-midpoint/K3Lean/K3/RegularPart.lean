import K3.Corner

/-! The regular part of the partial Legendre transform is the real part
of a holomorphic primitive on a full disk around the singularity. -/

noncomputable section
open Set Metric Complex
open scoped ComplexConjugate
namespace K3.Partial

namespace RegularPart

def G : ℂ → ℂ := Rectangular.reflect regular

theorem G_diff : DifferentiableOn ℂ G rectangle :=
  Rectangular.reflect_holomorphic (by norm_num : (0:ℝ) < 1/8)
    regular_cont regular_diff regular_trace

theorem G_axis {z : ℂ} (h : z ∈ rectangle) (hz : z.re = 0) :
    (G z).re = 0 := by
  rw [G, Rectangular.reflect_eq _ (le_of_eq hz.symm)]
  exact regular_trace z ⟨⟨hz.ge,h.1.2⟩,h.2⟩ hz

theorem G_symm {z : ℂ} (h : z ∈ rectangle) : G (-conj z) = -conj (G z) := by
  rcases lt_trichotomy z.re 0 with hn|hn|hn
  · simp [G, Rectangular.reflect, hn.not_ge, hn.le]
  · have he : -conj z = z := by apply Complex.ext <;> simp [hn]
    rw [he]
    apply Complex.ext <;> simp [G_axis h hn]
  · simp [G, Rectangular.reflect, hn.le, hn.not_ge]

variable {δ : ℝ} {H : ℂ → ℂ}

theorem primitive_symmetry (hd : 0 < δ) (hs : ball (0:ℂ) δ ⊆ rectangle)
    (hp : ∀ z ∈ ball (0:ℂ) δ, HasDerivAt H (G z) z)
    (h0 : H 0 = ((limitWeight / 2 : ℝ) : ℂ)) :
    ∀ z ∈ ball (0:ℂ) δ, H (-conj z) = conj (H z) := by
  let K := fun z : ℂ => conj (H (conj (-z)))
  have hk (z : ℂ) (hz : z ∈ ball (0:ℂ) δ) : HasDerivAt K (G z) z := by
    have hm : conj (-z) ∈ ball (0:ℂ) δ := by simpa [mem_ball] using hz
    have hh : HasDerivAt (conj ∘ H ∘ conj) (conj (G (conj (-z)))) (-z) :=
      hasDerivAt_conj_conj_iff.mpr (by simpa using hp _ hm)
    have h₁ := hh.comp z (hasDerivAt_id' z).neg
    apply h₁.congr_deriv
    simp [G_symm (hs hz)]
  have he : EqOn K H (ball (0:ℂ) δ) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hp z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => ((hk z hz).deriv.trans (hp z hz).deriv.symm))
      (mem_ball_self hd) (by simp only [K,neg_zero,map_zero,h0,conj_ofReal])
  intro z hz
  simpa [K] using congrArg (fun w : ℂ => conj w) (he hz)

def pt (u v : ℝ) : ℂ := (u : ℂ) + v * Complex.I

@[simp] theorem pt_re (u v : ℝ) : (pt u v).re = u := by simp [pt]
@[simp] theorem pt_im (u v : ℝ) : (pt u v).im = v := by simp [pt]
@[simp] theorem pt_zero : pt 0 0 = 0 := by simp [pt]

theorem pt_le {u v a b : ℝ} (ha : |a| ≤ |u|) (hb : |b| ≤ |v|) :
    ‖pt a b‖ ≤ ‖pt u v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm, normSq_apply, normSq_apply, pt_re, pt_re, pt_im, pt_im,
    ← sq, ← sq, ← sq, ← sq]
  exact add_le_add (sq_le_sq.mpr ha) (sq_le_sq.mpr hb)

private theorem endpoint {a b : ℝ} {f g : ℝ → ℝ} (h : f a = g a)
    (hd : ∀ x ∈ uIcc a b, ∃ d, HasDerivWithinAt f d (uIcc a b) x ∧
      HasDerivWithinAt g d (uIcc a b) x) : f b = g b := by
  have he (x : ℝ) (hx : x ∈ uIcc a b) :
      HasDerivWithinAt (f - g) 0 (uIcc a b) x := by
    obtain ⟨d, hf,hg⟩ := hd x hx
    simpa only [sub_self] using hf.sub hg
  have hr := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) he (C := 0) (fun _ _ => norm_zero.le)
    left_mem_uIcc right_mem_uIcc
  simpa [h, sub_eq_zero] using hr

private theorem small {q x : ℝ} (h : q ∈ uIcc 0 x) : |q| ≤ |x| := by
  have h₀ : (0:ℝ) ∈ Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  exact abs_le.mpr (uIcc_subset_Icc h₀ (show x ∈ Icc (-|x|) |x| from abs_le.mp le_rfl) h)

def potential (H : ℂ → ℂ) (u v : ℝ) := (H (pt u v) + LogField.J (pt u v)).re

variable (hs : ball (0:ℂ) δ ⊆ rectangle)
    (hp : ∀ z ∈ ball (0:ℂ) δ, HasDerivAt H (G z) z)

include hp in
theorem complex_derivative {u v : ℝ} (hu : 0 ≤ u) (hm : pt u v ∈ ball (0:ℂ) δ) :
    HasDerivAt (fun z => H z + LogField.J z) (Rectangular.field normal S (pt u v)) (pt u v) := by
  have h0 : 0 ≤ (pt u v).re := by simpa
  apply ((hp _ hm).fun_add (LogField.J_deriv h0)).congr_deriv
  rw [G, Rectangular.reflect_eq _ h0, regular, sub_add_cancel]

include hp in
theorem dx {u v : ℝ} (hu : 0 ≤ u) (hm : pt u v ∈ ball (0:ℂ) δ) :
    HasDerivAt (fun x => potential H x v) (normal u v) u := by
  have hd : HasDerivAt (fun x => pt x v) 1 u :=
    (hasDerivAt_id' u).ofReal_comp.add_const _
  have h := (complex_derivative hp hu hm).comp u hd
  simpa [Function.comp_def, potential] using reCLM.hasFDerivAt.comp_hasDerivAt u h

include hp in
theorem dy {u v : ℝ} (hu : 0 ≤ u) (hm : pt u v ∈ ball (0:ℂ) δ) :
    HasDerivAt (potential H u) (-S u v) v := by
  have hd : HasDerivAt (fun y => pt u y) Complex.I v := by
    simpa [pt] using (((hasDerivAt_id' v).ofReal_comp.mul_const Complex.I).const_add (u : ℂ))
  have h := (complex_derivative hp hu hm).comp v hd
  change HasDerivAt (fun w => potential H u w) (-S u v) v
  simpa [Function.comp_def, potential] using reCLM.hasFDerivAt.comp_hasDerivAt v h

include hs hp in
theorem value (h0 : H 0 = ((limitWeight / 2 : ℝ) : ℂ))
    (u v : ℝ) (hu : 0 ≤ u) (hm : ‖pt u v‖ < δ) :
    W u v = potential H u v := by
  have inside {x y : ℝ} (hx : |x| ≤ |u|) (hy : |y| ≤ |v|) :
      pt x y ∈ ball (0:ℂ) δ := by
    rw [mem_ball, dist_zero_right]
    exact (pt_le hx hy).trans_lt hm
  have ht : pt u v ∈ rectangle := hs (inside le_rfl le_rfl)
  have hI : u ∈ I := ⟨hu, by simpa using ht.1.2.le⟩
  have hB : v ∈ band width := by
    simpa [band] using (Ioo_subset_Icc_self ht.2)
  have hB₀ : (0:ℝ) ∈ band width := ⟨neg_nonpos.mpr width_pos.le, width_pos.le⟩
  have haxis : W u 0 = potential H u 0 := by
    apply endpoint (f := fun x => W x 0) (g := fun x => potential H x 0) (a := 0)
    · rw [W_origin, potential, pt_zero,h0, LogField.J_zero, add_zero,ofReal_re]
    intro x hx
    have hsub : uIcc 0 u ⊆ I := uIcc_subset_Icc I_zero hI
    have hpt : pt x 0 ∈ ball (0:ℂ) δ := inside (small hx) (by simp)
    exact ⟨_, (W_u_within (hsub hx) hB₀).mono hsub,
      (dx hp (hsub hx).1 hpt).hasDerivWithinAt⟩
  apply endpoint (f := W u) (g := potential H u) haxis
  intro y hy
  have hsub : uIcc 0 v ⊆ band width := uIcc_subset_Icc hB₀ hB
  exact ⟨_, (W_v_within hI (hsub hy)).mono hsub,
    (dy hp hu (inside le_rfl (small hy))).hasDerivWithinAt⟩

/-- A normalized primitive on one disk for the explicitly reflected field. -/
theorem primitive :
    ∃ δ : ℝ, 0 < δ ∧ ball (0:ℂ) δ ⊆ rectangle ∧
      ∃ H : ℂ → ℂ, H 0 = ((limitWeight / 2 : ℝ) : ℂ) ∧
        ∀ z ∈ ball (0:ℂ) δ, HasDerivAt H (G z) z := by
  have ho : IsOpen rectangle := isOpen_Ioo.reProdIm isOpen_Ioo
  have h0 : (0:ℂ) ∈ rectangle := ⟨by norm_num, ⟨neg_neg_of_pos width_pos,width_pos⟩⟩
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  exact ⟨δ,hd,hs,(G_diff.mono hs).isExactOn_ball.with_val_at _ _⟩


theorem regular_conj {z : ℂ} (hz : z ∈ side) :
    regular (conj z) = conj (regular z) := by
  have hu : z.re ∈ I := Ico_subset_Icc_self hz.1
  have hv : z.im ∈ band width := Ioo_subset_Icc_self hz.2
  have hl : LogField.L (conj z) = conj (LogField.L z) := by
    have h : z.arg ≠ Real.pi := fun he => ((arg_eq_pi_iff.mp he).1).not_ge hz.1.1
    simp only [LogField.L, log_conj z h, map_mul, conj_ofReal]
  rw [regular, regular, hl, map_sub]
  congr 1
  apply Complex.ext
  · simp [normal_neg hu hv]
  · simp [S_neg hu hv]

theorem G_odd {z : ℂ} (hz : z ∈ rectangle) : G (-z) = -G z := by
  have aux (w : ℂ) (hw : w ∈ rectangle) (h : 0 ≤ w.re) : G (-w) = -G w := by
    have hc : conj w ∈ rectangle := by
      have hi := hw.2
      refine ⟨hw.1,?_⟩
      change (conj w).im ∈ Ioo (-width) width
      rw [conj_im]
      exact ⟨neg_lt_neg hi.2, by linarith only [hi.1]⟩
    have he : G (conj w) = conj (G w) := by
      unfold G
      rw [Rectangular.reflect_eq _ (by simpa using h : 0 ≤ (conj w).re),
        Rectangular.reflect_eq _ h]
      exact regular_conj ⟨⟨h,hw.1.2⟩,hw.2⟩
    simpa [he] using G_symm hc
  rcases le_total 0 z.re with h|h
  · exact aux z hz h
  have hn : -z ∈ rectangle := by
    exact ⟨⟨neg_lt_neg hz.1.2, by rw [neg_re]; linarith only [hz.1.1]⟩,
      ⟨neg_lt_neg hz.2.2, by rw [neg_im]; linarith only [hz.2.1]⟩⟩
  exact neg_eq_iff_eq_neg.mp (by simpa using (aux (-z) hn (neg_nonneg.mpr h)).symm)

theorem primitive_even {δ : ℝ} {H : ℂ → ℂ}
    (hd : 0 < δ) (hs : ball (0:ℂ) δ ⊆ rectangle)
    (hp : ∀ z ∈ ball (0:ℂ) δ, HasDerivAt H (G z) z) :
    ∀ z ∈ ball (0:ℂ) δ, H (-z) = H z := by
  let K := fun z => H (-z)
  have hk (z : ℂ) (hz : z ∈ ball (0:ℂ) δ) : HasDerivAt K (G z) z := by
    have hm : -z ∈ ball (0:ℂ) δ := by simpa [mem_ball] using hz
    apply ((hp _ hm).comp z (hasDerivAt_id' z).neg).congr_deriv
    simp [G_odd (hs hz)]
  have he : EqOn K H (ball (0:ℂ) δ) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hp z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => ((hk z hz).deriv.trans (hp z hz).deriv.symm))
      (mem_ball_self hd) (by simp [K])
  exact fun _ hz => he hz

end RegularPart
open RegularPart

/-- A normalized holomorphic even function on a disk with real symmetry,
and with explicit derivative given by the regular field. -/
theorem analytic_even_decomposition :
    ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 δ) ∧
      H 0 = ((limitWeight / 2 : ℝ) : ℂ) ∧
      (∀ z ∈ ball (0:ℂ) δ, HasDerivAt H (RegularPart.G z) z) ∧
      (∀ z ∈ ball (0:ℂ) δ, H (-z) = H z) ∧
      (∀ z ∈ ball (0:ℂ) δ, H (conj z) = conj (H z)) ∧
      (∀ z ∈ ball (0:ℂ) δ, H (-conj z) = conj (H z)) ∧
      ∀ u v : ℝ, 0 ≤ u → ‖(u : ℂ) + v * Complex.I‖ < δ →
        W u v = (H ((u : ℂ) + v * Complex.I) + LogField.J ((u : ℂ) + v * Complex.I)).re := by
  obtain ⟨δ,hd,hs,H,h0,hp⟩ := RegularPart.primitive
  have ha : DifferentiableOn ℂ H (ball 0 δ) :=
    fun z hz => (hp z hz).differentiableAt.differentiableWithinAt
  have hsym := primitive_symmetry hd hs hp h0
  have he := primitive_even hd hs hp
  refine ⟨δ,hd,H,ha.analyticOnNhd isOpen_ball,h0,hp,he,?_,hsym,value hs hp h0⟩
  intro z hz
  exact (he (conj z) (by simpa [mem_ball] using hz)).symm.trans (hsym z hz)

/-- On a full disk the regular summand is holomorphic and reflected about
the imaginary axis. The identity for W holds throughout the closed half
of that disk, including the origin. -/
theorem analytic_decomposition :
    ∃ δ : ℝ, 0 < δ ∧ ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H (ball 0 δ) ∧
      H 0 = ((limitWeight / 2 : ℝ) : ℂ) ∧
      (∀ z ∈ ball (0:ℂ) δ, H (-conj z) = conj (H z)) ∧
      ∀ u v : ℝ, 0 ≤ u → ‖(u : ℂ) + v * Complex.I‖ < δ →
        W u v = (H ((u : ℂ) + v * Complex.I) + LogField.J ((u : ℂ) + v * Complex.I)).re := by
  obtain ⟨δ,hd,H,ha,h0,_,_,_,hsym,hval⟩ := analytic_even_decomposition
  exact ⟨δ,hd,H,ha,h0,hsym,hval⟩

end K3.Partial

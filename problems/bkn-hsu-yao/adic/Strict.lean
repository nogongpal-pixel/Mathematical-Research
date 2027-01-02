/-
Model ID: GPT-6 (exact ID unavailable)
Strict dual inequalities give a positive combination of all the generators.
This is used after discarding one sign in the pole arrangement.
-/
import Reflection
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Finset Module
namespace BKN.Reflection

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

def StrictOn (f : V →ₗ[ℝ] W) (U : Set V) (x : W) : Prop :=
  ∀ g : W →ₗ[ℝ] ℝ, g ≠ 0 → (∀ u ∈ U, 0 ≤ g (f u)) → 0 < g x

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem StrictOn.surjective {f : V →ₗ[ℝ] W} {U : Set V} {x : W} (h : StrictOn f U x) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨g,hg,kg⟩ := (LinearMap.range f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  have van : ∀ u, g (f u) = 0 := fun u => LinearMap.mem_ker.mp (kg ⟨u,rfl⟩)
  have a := h g hg (fun u _ => (van u).ge)
  have b := h (-g) (neg_ne_zero.mpr hg) (fun u _ => (neg_eq_zero.mpr (van u)).ge)
  change 0 < -g x at b
  exact (not_lt.mpr a.le) (neg_pos.mp b)

lemma scale_test {a b : ℝ} (h : ∀ c : ℝ, 0 < c → a < c * b) :
    a ≤ 0 ∧ 0 ≤ b := by
  have ab := (h 1 one_pos).trans_eq (one_mul b)
  have ne : ¬0 < a / b ∨ b = 0 := by
    by_contra! h'
    exact (h _ h'.1).ne (div_mul_cancel₀ a h'.2).symm
  exact ⟨le_of_not_gt (fun ap =>
    ne.elim (fun n => n (div_pos ap (ap.trans ab))) (ap.trans ab).ne'),
    le_of_not_gt (fun bn =>
      ne.elim (fun n => n (div_pos_of_neg_of_neg (ab.trans bn) bn)) bn.ne)⟩

theorem StrictOn.mem_image {f : V →ₗ[ℝ] W} {U : Set V} {x : W}
    (h : StrictOn f U x) (op : IsOpen U) (cv : Convex ℝ U) (ne : U.Nonempty)
    (cone : ∀ c : ℝ, 0 < c → ∀ u ∈ U, c • u ∈ U) : x ∈ f '' U := by
  by_contra bad
  have oi : IsOpen (f '' U) := f.toContinuousLinearMap.isOpenMap h.surjective U op
  obtain ⟨g,hg⟩ := geometric_hahn_banach_point_open (cv.linear_image f) oi bad
  obtain ⟨v,hv⟩ := ne
  have nz : g.toLinearMap ≠ 0 := by
    intro z
    have lt : g.toLinearMap x < g.toLinearMap (f v) := hg _ ⟨v,hv,rfl⟩
    rw [z] at lt
    exact lt_irrefl (0 : ℝ) lt
  have line : ∀ u ∈ U, g x ≤ 0 ∧ 0 ≤ g (f u) := by
    intro u hu
    apply scale_test
    intro c hc
    simpa only [map_smul, smul_eq_mul] using hg _ (Set.mem_image_of_mem f (cone c hc u hu))
  exact (not_lt.mpr (line v hv).1) (h _ nz fun u hu => (line u hu).2)

variable {ι E : Type} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def cut (D : Finset ι) (v : ι → ℝ) (i : ι) := if i ∈ D then 0 else v i

def combine (J B D : Finset ι) (h : ι → ℝ) (β : ι → E) :
    ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] E × ℝ where
  toFun w := (∑ i, coeff B w.1 (cut D w.2) i • β i,
    (∑ i ∈ J, h i * (w.1 i - cut D w.2 i)) + (∑ i ∈ B, h i * (w.1 i + cut D w.2 i)))
  map_add' w w' := by
    have key : ∀ i, cut D (w+w').2 i = cut D w.2 i + cut D w'.2 i := by
      intro i
      by_cases hi : i ∈ D
      · simp [cut, hi]
      · simp [cut, hi]
    have split : ∀ i, coeff B (w+w').1 (cut D (w+w').2) i =
        coeff B w.1 (cut D w.2) i + coeff B w'.1 (cut D w'.2) i := by
      intro i
      by_cases hi : i ∈ B
      · simp only [coeff, if_pos hi, key, Prod.fst_add, Pi.add_apply, add_sub_add_comm]
      · simp only [coeff, if_neg hi, key, Prod.fst_add, Pi.add_apply]
        exact add_add_add_comm _ _ _ _
    simp only [split, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq, true_and]
    simp only [Prod.fst_add, Pi.add_apply, key, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  map_smul' c w := by
    have key : ∀ i, cut D (c • w).2 i = c * cut D w.2 i := by
      intro i
      by_cases hi : i ∈ D
      · simp [cut, hi]
      · simp [cut, hi]
    have split : ∀ i, coeff B (c • w).1 (cut D (c • w).2) i =
        c * coeff B w.1 (cut D w.2) i := by
      intro i
      by_cases hi : i ∈ B
      · simp only [coeff, if_pos hi, key, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_sub]
      · simp only [coeff, if_neg hi, key, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_add]
    simp only [split, mul_smul, ← Finset.smul_sum, RingHom.id_apply,
      Prod.smul_mk, Prod.mk.injEq, true_and]
    simp only [key, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, ← mul_sub,
      ← mul_add]
    rw [mul_add c (∑ i ∈ J, h i * (w.1 i - cut D w.2 i))]
    simp only [Finset.mul_sum, mul_left_comm c]

def orthant (ι : Type) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {w | (∀ i, 0 < w.1 i) ∧ (∀ i, 0 < w.2 i)}

omit [DecidableEq ι] in
theorem orthant_mem {f : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] W} {x : W}
    (h : StrictOn f (orthant ι) x) : x ∈ f '' (orthant ι) := by
  have op : IsOpen {u : ι → ℝ | ∀ i, 0 < u i} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have cv : Convex ℝ {u : ι → ℝ | ∀ i, 0 < u i} := by
    rw [Set.setOf_forall]
    exact convex_iInter fun i => convex_halfSpace_gt (LinearMap.proj i).isLinear 0
  exact h.mem_image (op.prod op) (cv.prod cv)
    ⟨(1,1), fun _ => one_pos, fun _ => one_pos⟩ (fun _ hc _ hy =>
      ⟨fun i => mul_pos hc (hy.1 i), fun i => mul_pos hc (hy.2 i)⟩)

/-- Casselman's strict inequalities on the closed regions after a single
deletion, expressed by linear functionals on the projected hyperplane
times the reflection line, suffice for agreement in every pair. -/
theorem signs [FiniteDimensional ℝ E] {J B : Finset ι} {h : ι → ℝ} {β : ι → E} {x : E}
    (dis : Disjoint J B) (pos : ∀ i, 0 < h i)
    (bound : Fintype.card ι + J.card + B.card ≤ finrank ℝ E + 3)
    (ineq : ∀ D : Finset ι, D ⊆ J → D.card ≤ 1 →
      StrictOn (combine J B D h β) (orthant ι) (x,0)) : B = ∅ := by
  refine same_sign (β := β) (x := x) dis pos ?_ bound ?_
  · refine top_unique ?_
    intro y _
    obtain ⟨w,hw⟩ := (ineq ∅ (Finset.empty_subset _) (by simp)).surjective (y,0)
    rw [← show (combine J B ∅ h β w).1 = y from congrArg Prod.fst hw]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  intro D sub small
  obtain ⟨w, hw, eq⟩ := orthant_mem (ineq D sub small)
  refine ⟨w.1, cut D w.2, hw.1, ?_, ?_, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  · intro i
    by_cases hi : i ∈ D
    · simp [cut, hi]
    · simpa only [cut, if_neg hi] using (hw.2 i).le
  intro i hi
  simp [cut, hi]

/- Testing both signs of a generator amounts to omitting it. -/
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem omit_wall {f : V →ₗ[ℝ] W} {U : Set V} {x y : W}
    (plus : ∀ g : W →ₗ[ℝ] ℝ, g ≠ 0 → (∀ u ∈ U, 0 ≤ g (f u)) → 0 ≤ g y → 0 < g x)
    (minus : ∀ g : W →ₗ[ℝ] ℝ, g ≠ 0 → (∀ u ∈ U, 0 ≤ g (f u)) → 0 ≤ g (-y) → 0 < g x) :
    StrictOn f U x := by
  intro g hg hf
  rcases le_total 0 (g y) with hy | hy
  · exact plus g hg hf hy
  exact minus g hg hf ((map_neg g y).symm ▸ neg_nonneg.mpr hy)

end BKN.Reflection

#print axioms BKN.Reflection.StrictOn.surjective
#print axioms BKN.Reflection.StrictOn.mem_image
#print axioms BKN.Reflection.omit_wall
#print axioms BKN.Reflection.signs

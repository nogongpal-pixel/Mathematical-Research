/-
Model ID: GPT-6 (exact ID unavailable)
Hsu--Yao's real positive cones on a one-dimensional unramified torus
and algebraic regularity in the Laurent coordinate ring.
-/
import LineFamilies

noncomputable section
open Filter Topology
namespace BKN.Five.Line

/-- A translate of an open cone containing a full positive tail. -/
def Positive (C : Set ℝ) : Prop :=
  (∃ a : ℝ, ∃ U : Set ℝ, U.Nonempty ∧ IsOpen U ∧
    (∀ t : ℝ, 0 < t → ∀ u ∈ U, t*u ∈ U) ∧ C = (a + ·) '' U) ∧
  (∃ s : ℝ, ∀ t > s, t ∈ C)

def Above (C : Set ℝ) (x : ℂˣ) := ∃ t ∈ C, ‖(x:ℂ)‖ = (5:ℝ)^(-t)

lemma positive_tail (r : ℝ) : Positive (Set.Ioi r) := by
  refine ⟨⟨r,Set.Ioi 0,⟨1,show (0:ℝ) < 1 from zero_lt_one⟩,isOpen_Ioi,fun _ ht _ hu => mul_pos ht hu,?_⟩,r,fun _ => id⟩
  ext x
  constructor
  · intro h
    exact ⟨x-r,sub_pos.mpr (show r < x from h),add_sub_cancel _ _⟩
  rintro ⟨u,hu,rfl⟩
  exact lt_add_of_pos_right r (show (0:ℝ) < u from hu)

lemma eventually_iff {p : ℂ → Prop} :
    (∀ᶠ x : ℂ in 𝓝[≠] 0, p x) ↔
    ∃ C : Set ℝ, Positive C ∧ ∀ x : ℂˣ, Above C x → p x := by
  constructor
  · intro h
    obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    have ht : Tendsto (fun t : ℝ => (5:ℝ)^(-t)) atTop (𝓝 0) := (tendsto_rpow_atBot_of_base_gt_one 5 (by norm_num)).comp tendsto_neg_atTop_atBot
    obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    refine ⟨Set.Ioi a, positive_tail a,fun x hx => he ?_ x.ne_zero⟩
    obtain ⟨t,ht,e⟩ := hx
    rw [dist_zero_right,e]
    exact ha t (le_of_lt ht)
  rintro ⟨C,⟨_,s,hs⟩,hp⟩
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have ht := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  filter_upwards [ht.eventually (eventually_lt_atBot (-(s * Real.log 5))),eventually_mem_nhdsWithin] with x hx hn
  change Real.log ‖x‖ < -(s * Real.log 5) at hx
  change x ≠ 0 at hn
  have hb : s < -(Real.log ‖x‖) / Real.log 5 := (lt_div_iff₀ hl).mpr (by linarith)
  refine hp (Units.mk0 x hn) ⟨_,hs _ hb,?_⟩
  rw [Units.val_mk0,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5), ← neg_div,neg_neg,mul_div_cancel₀ _ hl.ne',Real.exp_log (norm_pos_iff.mpr hn)]

abbrev Regular := LaurentPolynomial ℂ
def evalAt (x : ℂˣ) : Regular →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) x

open LaurentPolynomial in
lemma sum_eval (s : Finset ℕ) (p : ℕ → ℂ) (j : ℕ → ℤ) :
    ∃ P : Regular, ∀ x : ℂˣ, evalAt x P = ∑ n ∈ s, p n * (x:ℂ) ^ j n := by
  refine ⟨∑ n ∈ s, C (p n) * T (j n), fun x => ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [evalAt,eval₂_C_mul_T,RingHom.id_apply,Units.val_zpow_eq_zpow_val]

open LaurentPolynomial in
lemma shift_eval (P : Regular) :
    ∃ (N : ℕ) (Q : Polynomial ℂ), ∀ x : ℂˣ, (x:ℂ)^N * evalAt x P = Q.eval (x:ℂ) := by
  obtain ⟨n,Q,h⟩ := P.exists_T_pow
  refine ⟨n,Q,fun x => ?_⟩
  have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) x) h
  rw [eval₂_toLaurent,map_mul,eval₂_T,Units.val_zpow_eq_zpow_val,zpow_natCast,mul_comm] at e
  exact e.symm

end BKN.Five.Line
#print axioms BKN.Five.Line.positive_tail
#print axioms BKN.Five.Line.eventually_iff
#print axioms BKN.Five.Line.sum_eval
#print axioms BKN.Five.Line.shift_eval

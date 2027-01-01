/-
Model ID: GPT-6 (exact ID unavailable)
The positive-cone restriction (HY Definition 2.6, C2) and evaluation
of the actual group algebra of the unramified parameter torus.
-/
import CompactPicture

noncomputable section
namespace BKN.Five.HY
open Filter Topology

abbrev RealTorus := ℝ × ℝ × ℝ

def realPart (q : Parameter) : RealTorus :=
  (‖(q.1:ℂ)‖, ‖(q.2.1:ℂ)‖, ‖(q.2.2:ℂ)‖)

/-- Only clause C2 is necessary here. The set can be larger than a ray. -/
def C2 (C : Set RealTorus) : Prop :=
  ∃ s₀ : ℝ, ∀ s > s₀, ((5:ℝ)^(-s), (1:ℝ), (1:ℝ)) ∈ C

theorem punctured {C : Set RealTorus} (h : C2 C) :
    ∀ᶠ X : ℂ in 𝓝[≠] 0, (‖X‖, (1:ℝ), (1:ℝ)) ∈ C := by
  obtain ⟨s₀,hs⟩ := h
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have ht := Real.tendsto_log_nhdsGT_zero.comp
    (tendsto_norm_nhdsNE_zero (E := ℂ))
  filter_upwards [ht.eventually (eventually_lt_atBot (-(s₀ * Real.log 5))),
    eventually_mem_nhdsWithin] with X hx hX
  change Real.log ‖X‖ < -(s₀ * Real.log 5) at hx
  change X ≠ 0 at hX
  have hb : s₀ < -(Real.log ‖X‖) / Real.log 5 :=
    (lt_div_iff₀ hl).mpr (by linarith)
  have H := hs _ hb
  rwa [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 5), ← neg_div,
    neg_neg, mul_div_cancel₀ _ hl.ne', Real.exp_log (norm_pos_iff.mpr hX)] at H

abbrev Regular := AddMonoidAlgebra ℂ Expo

/-- The value on a lattice point of the unramified character with coordinates q. -/
def unram (q : Parameter) : Multiplicative Expo →* ℂ where
  toFun a := (q.1:ℂ)^a.toAdd.1 * (q.2.1:ℂ)^a.toAdd.2.1 * (q.2.2:ℂ)^a.toAdd.2.2
  map_one' := by
    change (q.1:ℂ)^(0:ℤ) * (q.2.1:ℂ)^(0:ℤ) * (q.2.2:ℂ)^(0:ℤ) = 1
    simp
  map_mul' a b := by
    change (q.1:ℂ)^(a.toAdd.1+b.toAdd.1) * (q.2.1:ℂ)^(a.toAdd.2.1+b.toAdd.2.1) *
      (q.2.2:ℂ)^(a.toAdd.2.2+b.toAdd.2.2) = _
    rw [zpow_add₀ q.1.ne_zero,zpow_add₀ q.2.1.ne_zero,zpow_add₀ q.2.2.ne_zero]
    ac_rfl

def evalAt (q : Parameter) : Regular →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ Expo ℂ (unram q)

theorem regular_expansion (P : Regular) :
    ∃ s : Finset Expo, ∃ p : Expo → ℂ, ∀ q : Parameter,
      evalAt q P = laurent s p q.1 q.2.1 q.2.2 := by
  let a : Expo →₀ ℂ := P
  refine ⟨a.support,a,fun q => ?_⟩
  rw [evalAt, AddMonoidAlgebra.lift_apply]
  apply Finset.sum_congr (rfl : a.support = a.support)
  intro i _
  change a i * ((q.1:ℂ)^i.1 * (q.2.1:ℂ)^i.2.1 * (q.2.2:ℂ)^i.2.2) = _
  simp only [mul_assoc]
end BKN.Five.HY
#print axioms BKN.Five.HY.punctured
#print axioms BKN.Five.HY.regular_expansion

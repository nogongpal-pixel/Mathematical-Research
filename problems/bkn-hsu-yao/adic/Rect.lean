/-
Model ID: GPT-6 (exact ID unavailable)
Volumes of congruence rectangles for normalized unipotent Haar measure.
-/
import GroupTest

noncomputable section
open MeasureTheory Metric
namespace BKN.Five

local instance : MeasurableSpace F := borel F
local instance : BorelSpace F := ⟨rfl⟩

private abbrev ν₅ : Measure F := Measure.addHaarMeasure unitBall

private def congrBall (a : F) (m : ℤ) : Set F :=
  {x | ‖x - a‖ ≤ (5:ℝ)^(-m)}

private lemma compact_congrBall (a : F) (m : ℤ) : IsCompact (congrBall a m) := by
  have he : congrBall a m = closedBall a ((5:ℝ)^(-m)) := by
    ext x
    simp only [congrBall, Set.mem_setOf_eq, mem_closedBall, dist_eq_norm_sub]
  rw [he]
  exact isCompact_closedBall _ _

private lemma translate_congrBall (a : F) (m : ℤ) :
    ν₅.real (congrBall a m) = ν₅.real (congrBall 0 m) := by
  have he : congrBall a m = (fun x => -a + x) ⁻¹' congrBall 0 m := by
    ext x
    simp only [congrBall, Set.mem_preimage, Set.mem_setOf_eq, neg_zero, add_zero, sub_eq_add_neg,
      add_comm (-a)]
  rw [he, measureReal_def, measure_preimage_add, measureReal_def]

private lemma congrBall_residue (x : ℤ_[5]) (k : Fin 5) :
    (x : F) ∈ congrBall k.val 1 ↔ x.zmodRepr = k.val := by
  have h : (x : F) ∈ congrBall k.val 1 ↔
      (x - (k.val : ℤ_[5])) ∈ IsLocalRing.maximalIdeal ℤ_[5] := by
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    have h' := PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (x - (k.val : ℤ_[5])) 0
    simpa only [congrBall, Set.mem_setOf_eq, zpow_zero, zero_sub, Nat.cast_ofNat,
      PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] using h'.symm
  rw [h]
  exact ⟨fun hk => x.zmodRepr_unique _ k.isLt hk, fun hk => hk ▸ x.sub_zmodRepr_mem⟩

private lemma scaled_mem (x : F) (m : ℤ) (k : Fin 5) :
    x ∈ congrBall ((k.val : F) * (5:F)^m) (m+1) ↔
      x / (5:F)^m ∈ congrBall k.val 1 := by
  have h : (5:F)^m ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hpos : 0 < (5:ℝ)^(-m) := by positivity
  change ‖x - (k.val : F) * (5:F)^m‖ ≤ _ ↔ ‖x / (5:F)^m - k.val‖ ≤ _
  rw [div_sub' h, mul_comm _ (k.val : F), norm_div, diagonalInt, div_le_iff₀ hpos,
    neg_add, zpow_add₀ (by norm_num : (5:ℝ) ≠ 0), mul_comm ((5:ℝ)^(-m))]

private lemma scaled_zero (x : F) (m : ℤ) :
    x ∈ congrBall 0 m ↔ ‖x / (5:F)^m‖ ≤ 1 := by
  change ‖x - 0‖ ≤ _ ↔ _
  rw [sub_zero, norm_div, diagonalInt, div_le_iff₀ (by positivity), one_mul]

private lemma mk_residue (x : F) (k : Fin 5) (h : x ∈ congrBall k.val 1) :
    ‖x‖ ≤ 1 := by
  have hx : ‖x - (k.val : F)‖ ≤ 1 :=
    h.trans (by norm_num : (5:ℝ)^(-(1:ℤ)) ≤ 1)
  have hk : ‖(k.val : F)‖ ≤ 1 := by
    simpa only [PadicInt.norm_def, PadicInt.coe_natCast] using
      PadicInt.norm_le_one (k.val : ℤ_[5])
  have h' := (Padic.nonarchimedean (x - (k.val : F)) (k.val : F)).trans (max_le hx hk)
  rwa [sub_add_cancel] at h'

private def childBall (m : ℤ) (k : Fin 5) : Set F :=
  congrBall ((k.val : F) * (5:F)^m) (m+1)

/-- At every integer depth, each ball splits into five disjoint translates. -/
private lemma split_congrBall (m : ℤ) : congrBall 0 m = ⋃ k, childBall m k := by
  ext x
  rw [Set.mem_iUnion, scaled_zero]
  constructor
  · intro hx
    let y : ℤ_[5] := ⟨x / (5:F)^m, hx⟩
    let k : Fin 5 := ⟨y.zmodRepr, y.zmodRepr_lt_p⟩
    exact ⟨k, (scaled_mem x m k).mpr ((congrBall_residue y k).mpr rfl)⟩
  · rintro ⟨k,hk⟩
    exact mk_residue _ k ((scaled_mem x m k).mp hk)

private lemma childBall_disjoint (m : ℤ) :
    Pairwise (Function.onFun Disjoint (childBall m)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun x hi hj => hij (Fin.ext ?_)
  have hx := (scaled_mem x m i).mp hi
  let y : ℤ_[5] := ⟨x / (5:F)^m, mk_residue _ i hx⟩
  exact ((congrBall_residue y i).mp hx).symm.trans
    ((congrBall_residue y j).mp ((scaled_mem x m j).mp hj))

private lemma ball_step (m : ℤ) :
    ν₅.real (congrBall 0 m) = 5 * ν₅.real (congrBall 0 (m+1)) := by
  have hc (k : Fin 5) : IsCompact (childBall m k) := compact_congrBall _ _
  have h (k : Fin 5) : ν₅.real (childBall m k) = ν₅.real (congrBall 0 (m+1)) :=
    translate_congrBall _ _
  rw [split_congrBall, measureReal_iUnion_fintype (childBall_disjoint m)
    (fun k => (hc k).measurableSet) (fun k => (hc k).measure_ne_top)]
  simp [h]

private lemma ball_mass_zero (m : ℤ) :
    ν₅.real (congrBall 0 m) = (5:ℝ)^(-m) := by
  induction m using Int.induction_on with
  | zero =>
    have h : congrBall 0 0 = (unitBall : Set F) := by
      change congrBall 0 0 = closedBall 0 1
      ext x
      simp only [congrBall, Set.mem_setOf_eq, mem_closedBall, dist_eq_norm_sub, neg_zero,
        zpow_zero]
    rw [h, measureReal_def, Measure.addHaarMeasure_self, ENNReal.toReal_one, neg_zero, zpow_zero]
  | succ n ih =>
    have h := (ball_step n).symm.trans ih
    apply mul_left_cancel₀ (by norm_num : (5:ℝ) ≠ 0)
    have e : -(n:ℤ) = 1 + (-((n:ℤ)+1)) := by omega
    rw [h, e, zpow_add₀ (by norm_num : (5:ℝ) ≠ 0), zpow_one]
  | pred n ih =>
    rw [ball_step, sub_add_cancel, ih, neg_sub, sub_eq_add_neg,
      zpow_add₀ (by norm_num : (5:ℝ) ≠ 0), zpow_one]

private lemma μ_prod : μ = ν₅.prod ν₅ := by
  refine (Measure.addHaarMeasure_eq_iff box _).mpr ?_
  change (ν₅.prod ν₅) ((unitBall : Set F) ×ˢ (unitBall : Set F)) = 1
  rw [Measure.prod_prod, Measure.addHaarMeasure_self, one_mul]

theorem rectMass (i : ℤ × ℤ) (p : F × F) :
    μ.real {p' : F × F | ‖p'.1 - p.1‖ ≤ (5:ℝ)^(-(2*i.1)) ∧
      ‖p'.2 - p.2‖ ≤ (5:ℝ)^(-(2*i.2))} = (5:ℝ)^(-(2*(i.1+i.2))) := by
  change μ.real (congrBall p.1 (2*i.1) ×ˢ congrBall p.2 (2*i.2)) = _
  rw [μ_prod, measureReal_prod_prod, translate_congrBall, translate_congrBall p.2,
    ball_mass_zero, ball_mass_zero, mul_add, neg_add, zpow_add₀ (by norm_num : (5:ℝ) ≠ 0)]

end BKN.Five
#print axioms BKN.Five.rectMass

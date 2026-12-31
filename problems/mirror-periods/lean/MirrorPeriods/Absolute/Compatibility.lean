module

public import MirrorPeriods.Absolute.Coordinates
public import MirrorPeriods.Absolute.Transport

/-!
# Independence of the choice of marked label for a Cayley base
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} {j : α} {m : α → ℤ}

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem asInt_inj : Function.Injective (asInt (α := α)) := by
  intro x y h
  exact Finsupp.ext fun i => Nat.cast_injective (R := ℤ) (congrFun h i)

omit [Fintype β] in
theorem decode_inj (c : Chart) (ρ : α → β) (j : α) : Function.Injective (decode c ρ j) :=
  Function.LeftInverse.injective (encode_decode c ρ j)

omit [Fintype β] in
theorem forward_back (ρ : α → β) (j : α) (k : Exp α) :
    decode .trueMap ρ j (encode .trueMap ρ j (asInt k)) = asInt k :=
  decode_encode _ _ _ ⟨fun _ _ => Int.natCast_nonneg _,sum_nonneg fun _ _ => Int.natCast_nonneg _⟩

def forward (ρ : α → β) (j : α) : Exp α →+ Exp α where
  toFun k := encode .trueMap ρ j (asInt k)
  map_zero' := decode_inj .trueMap ρ j (by rw [forward_back,map_zero,map_zero])
  map_add' k l := decode_inj .trueMap ρ j (by rw [forward_back,map_add,map_add,forward_back,forward_back])

omit [Fintype β] in
theorem inLambda_forward (ρ : α → β) (j : α) (k : Exp α) :
    inLambda ρ j (forward ρ j k) = ordinaryExp ρ k := by
  change adjoin ρ (decode .trueMap ρ j (encode .trueMap ρ j (asInt k))) = _
  rw [forward_back]
  rfl

omit [Fintype β] in
theorem forward_inj (ρ : α → β) (j : α) : Function.Injective (forward ρ j) := by
  intro k l h
  apply ordinaryExp_inj ρ
  rw [← inLambda_forward ρ j,h,inLambda_forward]

theorem ordinary_extension (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (j : α) (p : Option β) :
    extendHom (forward_inj ρ j) (ordinaryPull a b ρ p) =
      fun k => original a b ρ (p.map Sum.inl) (initial + inLambda ρ j k) := by
  refine MvPowerSeries.ext fun k => ?_
  change coeff k (extendHom (forward_inj ρ j) (ordinaryPull a b ρ p)) =
    original a b ρ (p.map Sum.inl) (initial + inLambda ρ j k)
  by_cases h : ∃ l, forward ρ j l = k
  · obtain ⟨l,rfl⟩ := h
    rw [extend_coeff,coeff_apply,ordinaryPull,inLambda_forward]
  rw [extend_out _ _ h]
  symm
  by_contra he
  obtain ⟨l,hl⟩ := ordinary_covered p _ he
  exact h ⟨l,inLambda_injective ρ j ((inLambda_forward ρ j l).trans (add_left_cancel hl).symm)⟩

theorem chart_extension (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (j : α) :
    extendHom (forward_inj ρ j) (baseUnit a b ρ (ρ j)) = originalUnit a b ρ .base j := by
  have hc : constantCoeff (ordinaryPull a b ρ none) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_apply,ordinaryPull,map_zero,add_zero]
    exact F_initial _ _ _
  have hz : constantCoeff (ordinaryPull a b ρ (some (ρ j))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_apply,ordinaryPull,map_zero,add_zero]
    exact G_initial _ _ _ _
  rw [baseUnit,extend_exp _ (by rw [map_mul,hz,zero_mul]),map_mul,extend_inv _ hc,
    ordinary_extension,ordinary_extension]
  rfl

omit [Fintype β] in
theorem qExp_forward (ρ : α → β) (j : α) (k : Exp α) :
    qExp .base ρ j (forward ρ j k) = baseExp ρ (ρ j) k := by
  rw [qExp,inLambda_forward]
  rfl

theorem chart_base_matches (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (j : α) (e : β ⊕ α → ℤ) :
    qCoeff .base (shifted a b ρ) ρ j e = baseCoefficient a b ρ (ρ j) e := by
  by_cases h : ∃ k, qExp .base ρ j k = e
  · obtain ⟨k,rfl⟩ := h
    rw [qCoeff_at,← unit_matches,← chart_extension]
    by_cases hk : ∃ l, forward ρ j l = k
    · obtain ⟨l,rfl⟩ := hk
      rw [extend_coeff,qExp_forward,base_at]
    have he : ¬ ∃ l, baseExp ρ (ρ j) l = qExp .base ρ j k := fun ⟨l,hl⟩ =>
      hk ⟨l,qExp_injective .base ρ j ((qExp_forward ρ j l).trans hl)⟩
    rw [extend_out _ _ hk,baseCoefficient,dite_eq_right he]
  have he : ¬ ∃ l, baseExp ρ (ρ j) l = e := fun ⟨l,hl⟩ =>
    h ⟨forward ρ j l,(qExp_forward ρ j l).trans hl⟩
  rw [qCoeff,dite_eq_right h,baseCoefficient,dite_eq_right he]

theorem original_matches (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (p : β ⊕ α) (e : β ⊕ α → ℤ) :
    asCoefficient a b ρ p e = coefficient a b ρ p e := by
  rcases p with i|j
  · by_cases h : ∃ x, ρ x = i
    · rw [asCoefficient,coefficient,dite_eq_left h,chart_base_matches,h.choose_spec]
    rw [asCoefficient,coefficient,dite_eq_right h,base_empty_array _ _ h]
  exact chart_matches _ _ _ _ _ _

/-- Adolphson–Sperber 6.3 with the original exponent v, omitted negative supports and
the individual product/symmetric-function coefficients of Theorem 4.11. -/
theorem original_6_3 (hD : Distinguished a b ρ) (p : β ⊕ α) (e : β ⊕ α → ℤ) :
    ∃ z : ℤ, (z:ℚ) = asCoefficient a b ρ p e := by
  rw [original_matches]
  exact conjecture_6_3 hD _ _

end MirrorPeriods.AS

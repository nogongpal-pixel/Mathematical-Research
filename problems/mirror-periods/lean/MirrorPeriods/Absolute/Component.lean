module

public import MirrorPeriods.Absolute.Pointed

/-!
# Bleau–Sheridan component coefficients on the integer lattice
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.Rows


open MirrorPeriods.Lattice Variables AS

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {v : α → ι → ℤ} {ρ : α → β} {j : α}

/-- Coefficient array in the original Laurent exponents. -/
def restore (c : Chart) (ρ : α → β) (j : α) (A : QRing α) (e : α → ℤ) : ℚ :=
  if inCone c ρ j e then coeff (encode c ρ j e) A else 0

def coordinate (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) (e : α → ℤ) : ℚ :=
  restore c ρ j (mirror c v ρ j) (e - Pi.single j 1)

def NoExceptional (v : α → ι → ℤ) (ρ : α → β) (j : α) : Prop :=
  ∀ m : α → ℤ, relation v m = 0 → inCone .trueMap ρ j m → 0 ≤ m j

omit [Fintype β] in
theorem restore_at (c : Chart) (ρ : α → β) (j : α) (A : QRing α) (k : Exp α) :
    restore c ρ j A (decode c ρ j k) = coeff k A := by
  rw [restore,ite_eq_left (decode_mem _ _ _ _),encode_decode]

omit [Fintype β] in
theorem restore_inj (c : Chart) (ρ : α → β) (j : α) :
    Function.Injective (restore c ρ j) := by
  intro A B h
  refine MvPowerSeries.ext fun k => ?_
  rw [← restore_at c ρ j,← restore_at c ρ j B,h]

theorem coordinate_integral (hD : Contracting (delta v ρ)) (c : Chart) (j : α) (e : α → ℤ) :
    ∃ n : ℤ, (n:ℚ) = coordinate c v ρ j e := by
  unfold coordinate restore
  split
  · exact integrality_contracting hD c j _
  exact ⟨0,Int.cast_zero⟩

theorem coordinate_support (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) (e : α → ℤ)
    (h : coordinate c v ρ j e ≠ 0) :
    relation v e = v j ∧ inCone c ρ j (e - Pi.single j 1) := by
  let k := e - Pi.single j (1:ℤ)
  have hk : inCone c ρ j k := by
    by_contra hn
    exact h (ite_eq_right hn)
  rw [coordinate,restore,ite_eq_left hk] at h
  have he := mirror_pure c v ρ j _ h
  rw [weight,AddMonoidHom.comp_apply,decode_encode _ _ _ hk] at he
  unfold k at he
  rw [map_sub,relation_single,one_smul,sub_eq_zero] at he
  exact ⟨he,hk⟩

omit [Fintype β] in
theorem forward_apply (ρ : α → β) (j : α) (k : Exp α) :
    decode .trueMap ρ j (forward ρ j k) = asInt k := forward_back ρ j k

omit [Fintype β] in
theorem forward_range (ρ : α → β) (j : α) (k : Exp α) :
    (∃ l, forward ρ j l = k) ↔ inCone .naive ρ j (decode .trueMap ρ j k) := by
  constructor
  · rintro ⟨l,rfl⟩
    rw [forward_apply,← decode_naive ρ j]
    exact decode_mem _ _ _ _
  intro hm
  refine ⟨encode .naive ρ j (decode .trueMap ρ j k),decode_inj .trueMap ρ j ?_⟩
  rw [forward_apply,← decode_naive ρ j,decode_encode _ _ _ hm]

omit [Fintype β] in
theorem restore_extension (ρ : α → β) (j : α) (A : QRing α) :
    restore .trueMap ρ j (extendHom (forward_inj ρ j) A) = restore .naive ρ j A := by
  funext e
  by_cases ht : inCone .trueMap ρ j e
  · obtain ⟨k,rfl⟩ : ∃ k, decode .trueMap ρ j k = e := ⟨_,decode_encode _ _ _ ht⟩
    rw [restore_at]
    by_cases hk : ∃ l, forward ρ j l = k
    · obtain ⟨l,rfl⟩ := hk
      rw [extend_coeff,forward_apply,← decode_naive ρ j,restore_at]
    rw [extend_out _ _ hk,restore,ite_eq_right (mt (forward_range _ _ _).mpr hk)]
  have hn : ¬ inCone .naive ρ j e := fun h => ht ⟨fun i _ => h i,sum_nonneg fun i _ => h i⟩
  rw [restore,restore,ite_eq_right ht,ite_eq_right hn]

theorem restore_period (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    restore .trueMap ρ j (period .trueMap v ρ j) = restore .naive ρ j (period .naive v ρ j) := by
  funext m
  by_cases hn : inCone .naive ρ j m
  · have ht : inCone .trueMap ρ j m := ⟨fun i _ => hn i,sum_nonneg fun i _ => hn i⟩
    simp only [restore,ite_eq_left ht,ite_eq_left hn,coeff_apply,period,
      decode_encode _ _ _ ht,decode_encode _ _ _ hn]
  rw [restore,restore,ite_eq_right hn]
  split
  · rename_i ht
    have hj : ¬ 0 ≤ m j := fun h => hn fun i => if hi : i = j then hi ▸ h else ht.1 i hi
    simp [coeff_apply,period,decode_encode _ _ _ ht,markedPeriod,hj]
  rfl

theorem restore_numerator (he : NoExceptional v ρ j) :
    restore .trueMap ρ j (numerator .trueMap v ρ j) =
      restore .naive ρ j (numerator .naive v ρ j) := by
  funext m
  by_cases hn : inCone .naive ρ j m
  · have ht : inCone .trueMap ρ j m := ⟨fun i _ => hn i,sum_nonneg fun i _ => hn i⟩
    simp only [restore,ite_eq_left ht,ite_eq_left hn,coeff_apply,numerator,
      decode_encode _ _ _ ht,decode_encode _ _ _ hn]
  rw [restore,restore,ite_eq_right hn]
  split
  · rename_i ht
    have hr : relation v m ≠ 0 := fun h => hn fun i =>
      if hi : i = j then hi ▸ he m h ht else ht.1 i hi
    simp only [coeff_apply,numerator,decode_encode _ _ _ ht,ite_eq_right hr]
  rfl

theorem no_exceptional_log (he : NoExceptional v ρ j) :
    extendHom (forward_inj ρ j) (logMirror .naive v ρ j) = logMirror .trueMap v ρ j := by
  have hd := restore_inj .trueMap ρ j ((restore_extension ρ j _).trans (restore_period v ρ j).symm)
  have ht := restore_inj .trueMap ρ j ((restore_extension ρ j _).trans (restore_numerator he).symm)
  rw [logMirror,logMirror,map_mul,ht,extend_inv _ (period_const _ _ _ _),hd]

theorem no_exceptional_map (he : NoExceptional v ρ j) :
    extendHom (forward_inj ρ j) (mirror .naive v ρ j) = mirror .trueMap v ρ j := by
  rw [mirror,mirror,extend_exp _ (log_const _ _ _ _),no_exceptional_log he]

theorem no_exceptional_coordinate (he : NoExceptional v ρ j) :
    coordinate .trueMap v ρ j = coordinate .naive v ρ j := by
  funext e
  rw [coordinate,coordinate,← no_exceptional_map he,restore_extension]

end MirrorPeriods.Rows

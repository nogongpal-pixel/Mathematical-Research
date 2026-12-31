module

public import MirrorPeriods.Absolute.Original

/-!
# The distinguished row and all ordinary rows in the original coordinates
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} {j : α} {m : α → ℤ}

def term (c : Option Coordinate) (ρ : α → β) (j : α) (m : α → ℤ) : ℚ :=
  match c with
  | none => markedPeriod ρ j m
  | some d => factor d ρ j m

theorem packet_others (c : Option Coordinate) (hm : inCone .trueMap ρ j m) {i : β}
    (hi : i ∈ others ρ j) :
    packet (pointer ρ j c) ρ m i =
      (-1:ℚ)^total (row ρ i) m * multinomial (row ρ i) m := by
  have hn {x} (h : x ∈ row ρ i) : x ≠ j := fun he =>
    mem_others.mp hi ((mem_row.mp h).symm.trans (congrArg ρ he))
  refine packet_plain _ ?_ ?_ (fun _ hx => hm.1 _ (hn hx))
  · rcases c with _|(_|_) <;> simp [pointer,label,(mem_others.mp hi).symm]
  intro x hx
  rcases c with _|(_|_) <;> simp [pointer,label,(hn hx).symm]

omit [Fintype β] in
theorem packet_special (c : Option Coordinate) (hm : inCone .trueMap ρ j m) :
    packet (pointer ρ j c) ρ m (ρ j) =
      (-1:ℚ)^total (row ρ (ρ j)) m * term c ρ j m := by
  have hb : adjoin ρ m (.inl (ρ j)) = -(total (row ρ (ρ j)) m : ℤ) := by
    rw [total,Int.toNat_of_nonneg hm.2]
    rfl
  have hx (x : α) (h : x ∈ peers ρ j) : pointer ρ j c ≠ some (.inr x) := by
    rcases c with _|(_|_) <;> simp [pointer,label,(mem_peers.mp h).1.symm]
  have hn (x : α) (h : x ∈ peers ρ j) : 0 ≤ adjoin ρ m (.inr x) := hm.1 _ (mem_peers.mp h).1
  rw [packet,← full_row,prod_insert (self_not_mem _ _),factors _ _ _ hx hn]
  rw [entry,entry,hb]
  have hf : fac (row ρ (ρ j)) m = (↑(m j).toNat.factorial : ℚ) * fac (peers ρ j) m := by
    rw [fac,← full_row,prod_insert (self_not_mem _ _)]
    rfl
  have hl (x : α) : adjoin ρ m (.inr x) = m x := rfl
  simp only [hl,initial,Sum.elim_inl,Sum.elim_inr,Int.cast_zero,Int.cast_neg,Int.cast_one,
    insertion_base,bracket_base,full_row]
  by_cases he : 0 ≤ m j
  · rcases c with _|(_|_) <;>
      simp [term,pointer,label,markedPeriod,factor,he,insertion_at_zero he,bracket_at_zero he,
        multinomial,hf,div_eq_mul_inv] <;> ring
  have he' := lt_of_not_ge he
  rcases c with _|(_|_) <;>
    simp [term,pointer,label,markedPeriod,factor,he,insertion_negative he',bracket_negative he',
      correction,div_eq_mul_inv]
  ring

omit [DecidableEq α] in
theorem sum_total (hm : inCone .trueMap ρ j m) :
    ((∑ i, total (row ρ i) m : ℕ) : ℤ) = ∑ x, m x := by
  have h (i : β) : (total (row ρ i) m : ℤ) = ∑ x ∈ row ρ i, m x :=
    Int.toNat_of_nonneg (neg_nonpos.mp (((signs_iff ρ j m).mpr hm).1 i))
  simp only [Nat.cast_sum,h]
  exact sum_fiberwise univ ρ m

theorem all_packets (c : Option Coordinate) (hm : inCone .trueMap ρ j m) :
    ∏ t, entry (pointer ρ j c) (adjoin ρ m) t =
      (-1:ℚ)^(∑ x, m x) * (term c ρ j m * remaining ρ j m) := by
  rw [split_rows,← mul_prod_erase _ _ (mem_univ (ρ j)),packet_special c hm]
  have h := prod_congr (s₁ := others ρ j) rfl (fun _ hi => packet_others c hm hi)
  rw [others] at h
  rw [h,prod_mul_distrib,remaining,others,← sum_total hm,zpow_natCast,
    ← prod_pow_eq_pow_sum,← mul_prod_erase _ _ (mem_univ (ρ j))]
  ring

/-- Remove exactly the initial monomial and index by the nonnegative chart. -/
def pulled (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (j : α) (c : Option Coordinate) : QRing α :=
  fun k => original a b ρ (pointer ρ j c) (initial + inLambda ρ j k)

theorem pulled_coeff (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (j : α) (c : Option Coordinate) (k : Exp α) :
    coeff k (pulled a b ρ j c) =
      let m := decode .trueMap ρ j k
      (-1:ℚ)^(parity ρ j k) *
        (if relation (shifted a b ρ) m = 0 then term c ρ j m * remaining ρ j m else 0) := by
  have hm := decode_mem .trueMap ρ j k
  rw [coeff_apply,pulled,inLambda,AddMonoidHom.comp_apply,original_adjoin _ _ _ hm,all_packets c hm]
  simp only [parity,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_ite,mul_zero]

theorem pulled_F (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (j : α) :
    pulled a b ρ j none = F (shifted a b ρ) ρ j := by
  refine MvPowerSeries.ext fun k => ?_
  rw [pulled_coeff,F,coeff_twist]
  rfl

theorem pulled_G (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (j : α) (c : Coordinate) :
    pulled a b ρ j (some c) = G c (shifted a b ρ) ρ j := by
  refine MvPowerSeries.ext fun k => ?_
  rw [pulled_coeff,G,coeff_twist]
  rfl

end MirrorPeriods.AS

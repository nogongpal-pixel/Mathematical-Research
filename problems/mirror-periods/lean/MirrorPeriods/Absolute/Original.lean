module

public import MirrorPeriods.Absolute.Bracket

/-!
# The original Cayley coefficient arrays before centering or removing a monomial
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} {j : α} {m : α → ℤ}

/-- The initial exponent v from (6.1), including all the base variables. -/
def initial : β ⊕ α → ℤ := Sum.elim (fun _ => -1) (fun _ => 0)

/-- For p = none this is negative support, for p = some t it omits the index t. -/
def nsupp (p : Option (β ⊕ α)) (e : β ⊕ α → ℤ) : Set (β ⊕ α) :=
  {t | p ≠ some t ∧ e t < 0}

/-- One of the factors in the product for F or for the regular part G. -/
def entry (p : Option (β ⊕ α)) (l : β ⊕ α → ℤ) (t : β ⊕ α) : ℚ :=
  if p = some t then insertion (l t) (initial t) else bracket (l t) (initial t)

/-- Theorem 4.11 with the original exponents e = v + l, before any substitution. -/
def original (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (p : Option (β ⊕ α))
    (e : β ⊕ α → ℤ) : ℚ :=
  if CayleyRelation a b ρ (e - initial) ∧ nsupp p e = nsupp p initial then
    ∏ t, entry p (e - initial) t
  else 0

def pointer (ρ : α → β) (j : α) (c : Option Coordinate) : Option (β ⊕ α) :=
  c.map fun d => label d ρ j

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem nsupp_eq (p : Option (β ⊕ α)) (l : β ⊕ α → ℤ) :
    nsupp p (initial+l) = nsupp p initial ↔
      (∀ i, p ≠ some (.inl i) → l (.inl i) ≤ 0) ∧
      (∀ x, p ≠ some (.inr x) → 0 ≤ l (.inr x)) := by
  simp only [Set.ext_iff,Sum.forall,nsupp,Set.mem_ofPred_eq,Pi.add_apply,initial,
    Sum.elim_inl,Sum.elim_inr,zero_add]
  grind

theorem support_entry (p : Option (β ⊕ α)) {l : β ⊕ α → ℤ}
    (hl : ∀ i, l (.inl i) ≤ 0) (h : ∏ t, entry p l t ≠ 0) :
    nsupp p (initial+l) = nsupp p initial := by
  refine (nsupp_eq _ _).mpr ⟨fun i _ => hl i, fun x hx => ?_⟩
  by_contra! he
  apply (prod_ne_zero_iff.mp h (.inr x) (mem_univ _))
  simp [entry,initial,hx,bracket_negative he]

theorem original_adjoin (a : α → ι → ℤ) (b : β → ι → ℤ)
    (p : Option (β ⊕ α)) (hm : inCone .trueMap ρ j m) :
    original a b ρ p (initial + adjoin ρ m) =
      if relation (shifted a b ρ) m = 0 then ∏ t, entry p (adjoin ρ m) t else 0 := by
  simp only [original,add_sub_cancel_left,cayley_iff]
  by_cases hs : nsupp p (initial + adjoin ρ m) = nsupp p initial
  · simp [hs]
  have he : ∏ t, entry p (adjoin ρ m) t = 0 := by
    by_contra hn
    exact hs (support_entry p ((signs_iff ρ j m).mpr hm).1 hn)
  simp [he]

omit [DecidableEq α] in
theorem nsupp_signs (c : Option Coordinate) {l : β ⊕ α → ℤ}
    (hl : CayleyRelation a b ρ l)
    (hs : nsupp (pointer ρ j c) (initial + l) = nsupp (pointer ρ j c) initial) :
    Signs j l := by
  obtain ⟨hb,hx⟩ := (nsupp_eq _ _).mp hs
  constructor
  · intro i
    by_cases he : pointer ρ j c = some (.inl i)
    · have hp : ∀ x, 0 ≤ l (.inr x) := fun x => hx _ (by rw [he]; simp)
      rw [eq_neg_of_add_eq_zero_left (hl.2 i)]
      exact neg_nonpos.mpr (sum_nonneg fun x _ => hp x)
    exact hb i he
  intro x he
  apply hx
  rcases c with _|(_|_) <;> simp [pointer,label,he.symm]

theorem original_covered (c : Option Coordinate) (e : β ⊕ α → ℤ)
    (he : original a b ρ (pointer ρ j c) e ≠ 0) :
    ∃ k : Exp α, weight .trueMap (shifted a b ρ) ρ j k = 0 ∧
      e = initial + inLambda ρ j k := by
  have h : CayleyRelation a b ρ (e - initial) ∧
      nsupp (pointer ρ j c) e = nsupp (pointer ρ j c) initial := by
    by_contra hn
    exact he (ite_eq_right hn)
  have hs : Signs j (e-initial) := nsupp_signs c h.1 (by simpa only [add_sub_cancel] using h.2)
  obtain ⟨k,hk,hk'⟩ := (exponents a b ρ j _).mp ⟨h.1,hs⟩
  exact ⟨k,hk, by rw [hk',add_sub_cancel]⟩

/-- One row, including its base, in the literal product formula. -/
def packet (p : Option (β ⊕ α)) (ρ : α → β) (m : α → ℤ) (i : β) : ℚ :=
  entry p (adjoin ρ m) (.inl i) * ∏ x ∈ row ρ i, entry p (adjoin ρ m) (.inr x)

theorem split_rows (p : Option (β ⊕ α)) (ρ : α → β) (m : α → ℤ) :
    ∏ t, entry p (adjoin ρ m) t = ∏ i, packet p ρ m i := by
  simp only [Fintype.prod_sum_type,packet,prod_mul_distrib,row,prod_fiberwise]

omit [Fintype α] [Fintype β] in
theorem factors (p : Option (β ⊕ α)) (l : β ⊕ α → ℤ) (T : Finset α)
    (hx : ∀ x ∈ T, p ≠ some (.inr x)) (hn : ∀ x ∈ T, 0 ≤ l (.inr x)) :
    ∏ x ∈ T, entry p l (.inr x) = (fac T fun x => l (.inr x))⁻¹ := by
  rw [fac,← prod_inv_distrib]
  refine prod_congr rfl fun x h => ?_
  exact (ite_eq_right (hx x h)).trans (bracket_at_zero (hn x h))

omit [Fintype β] in
theorem packet_plain (p : Option (β ⊕ α)) {i : β} (hi : p ≠ some (.inl i))
    (hx : ∀ x ∈ row ρ i, p ≠ some (.inr x)) (hn : ∀ x ∈ row ρ i, 0 ≤ m x) :
    packet p ρ m i = (-1:ℚ)^total (row ρ i) m * multinomial (row ρ i) m := by
  rw [packet,factors _ _ _ hx hn]
  have ht : adjoin ρ m (.inl i) = -(total (row ρ i) m : ℤ) := by
    rw [total,Int.toNat_of_nonneg (sum_nonneg hn)]
    rfl
  rw [entry,ite_eq_right hi,ht]
  change bracket _ (-1) * (fac _ m)⁻¹ = _
  rw [bracket_base,multinomial,div_eq_mul_inv,mul_assoc]

end MirrorPeriods.AS

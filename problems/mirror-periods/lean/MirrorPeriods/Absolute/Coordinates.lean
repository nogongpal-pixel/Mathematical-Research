module

public import MirrorPeriods.Absolute.Packet

/-!
# Integer coefficients with the unmodified Adolphson–Sperber input arrays
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
open scoped Classical
namespace MirrorPeriods.AS

open MirrorPeriods.Lattice Variables Rows

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {a : α → ι → ℤ} {b : β → ι → ℤ} {ρ : α → β} {j : α} {m : α → ℤ}

def originalUnit (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (c : Coordinate) (j : α) : QRing α :=
  expSeries (pulled a b ρ j (some c) * (pulled a b ρ j none)⁻¹)

/-- Restore the input variables and multiply by the coordinate λ. -/
def originalChart (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (c : Coordinate) (j : α) (e : β ⊕ α → ℤ) : ℚ :=
  if h : ∃ k, qExp c ρ j k = e then coeff h.choose (originalUnit a b ρ c j) else 0

theorem unit_matches (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (c : Coordinate) (j : α) :
    originalUnit a b ρ c j = coordinateUnit c (shifted a b ρ) ρ j := by
  rw [originalUnit,pulled_F,pulled_G,coordinateUnit]

theorem chart_matches (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (c : Coordinate) (j : α) (e : β ⊕ α → ℤ) :
    originalChart a b ρ c j e = qCoeff c (shifted a b ρ) ρ j e := by
  simp only [originalChart,unit_matches,qCoeff]

theorem F_initial (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) :
    original a b ρ none initial = 1 := by
  have hz : CayleyRelation a b ρ 0 := by simp [CayleyRelation]
  simp [original,hz,entry,bracket]

theorem G_initial (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (p : β ⊕ α) :
    original a b ρ (some p) initial = 0 := by
  have hz : CayleyRelation a b ρ 0 := by simp [CayleyRelation]
  simp only [original,sub_self,hz,and_self,ite_true]
  exact prod_eq_zero (mem_univ p) (by simp [entry,insertion])

theorem empty_raw (a : α → ι → ℤ) (b : β → ι → ℤ) {i : β} (he : ¬ ∃ j, ρ j = i)
    (e : β ⊕ α → ℤ) : original a b ρ (some (.inl i)) e = 0 := by
  have h : row ρ i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨x,mem_row.mp hx⟩
  unfold original
  split
  · rename_i hc
    have hi := hc.1.2 i
    rw [h,sum_empty,add_zero] at hi
    exact prod_eq_zero (mem_univ (.inl i)) (by rw [entry,ite_eq_left rfl,hi]; simp [insertion])
  rfl

def ordinaryExp (ρ : α → β) : Exp α →+ (β ⊕ α → ℤ) := (adjoin ρ).comp asInt

omit [Fintype β] [DecidableEq α] in
theorem ordinaryExp_inj (ρ : α → β) : Function.Injective (ordinaryExp ρ) := by
  intro k l h
  apply Finsupp.ext
  intro x
  exact Nat.cast_injective (R := ℤ) (show (k x:ℤ) = l x from congrFun h (.inr x))

def ordinaryPull (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (p : Option β) : QRing α :=
  fun k => original a b ρ (p.map Sum.inl) (initial + ordinaryExp ρ k)

theorem ordinary_covered (p : Option β) (e : β ⊕ α → ℤ)
    (he : original a b ρ (p.map Sum.inl) e ≠ 0) :
    ∃ k : Exp α, e = initial + ordinaryExp ρ k := by
  have h : CayleyRelation a b ρ (e-initial) ∧
      nsupp (p.map Sum.inl) e = nsupp (p.map Sum.inl) initial := by
    by_contra hn
    exact he (ite_eq_right hn)
  have hs := (nsupp_eq (p.map Sum.inl) (e-initial)).mp (by rw [add_sub_cancel,h.2])
  have hn : ∀ x, 0 ≤ (e-initial : β ⊕ α → ℤ) (.inr x) :=
    fun x => hs.2 x (by cases p <;> simp)
  refine ⟨toExp (fun x => (e-initial : β ⊕ α → ℤ) (.inr x)),?_⟩
  rw [ordinaryExp,AddMonoidHom.comp_apply,asInt_toExp hn,recover h.1,add_sub_cancel]

def baseUnit (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (i : β) : QRing α :=
  expSeries (ordinaryPull a b ρ (some i) * (ordinaryPull a b ρ none)⁻¹)

theorem base_trivial (a : α → ι → ℤ) (b : β → ι → ℤ) {i : β} (he : ¬ ∃ j, ρ j = i) :
    baseUnit a b ρ i = 1 := by
  have hz : ordinaryPull a b ρ (some i) = 0 := MvPowerSeries.ext fun k => by
    rw [map_zero,coeff_apply,ordinaryPull,Option.map_some,empty_raw a b he]
  rw [baseUnit,hz,zero_mul,exp_zero]

def baseExp (ρ : α → β) (i : β) (k : Exp α) : β ⊕ α → ℤ :=
  Pi.single (.inl i) 1 + ordinaryExp ρ k

def baseCoefficient (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (i : β)
    (e : β ⊕ α → ℤ) : ℚ :=
  if h : ∃ k, baseExp ρ i k = e then coeff h.choose (baseUnit a b ρ i) else 0

/-- All coordinates. A base uses the full ordinary orthant, without choosing a nonbase
label or treating a base-only row as an exception in the definition. -/
def asCoefficient (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β)
    (p : β ⊕ α) (e : β ⊕ α → ℤ) : ℚ :=
  match p with
  | .inl i => baseCoefficient a b ρ i e
  | .inr j => originalChart a b ρ .label j e

theorem base_at (a : α → ι → ℤ) (b : β → ι → ℤ) (ρ : α → β) (i : β) (k : Exp α) :
    baseCoefficient a b ρ i (baseExp ρ i k) = coeff k (baseUnit a b ρ i) := by
  have he : ∃ l, baseExp ρ i l = baseExp ρ i k := ⟨k,rfl⟩
  rw [baseCoefficient,dite_eq_left he,ordinaryExp_inj ρ (add_left_cancel he.choose_spec)]

theorem base_empty_array (a : α → ι → ℤ) (b : β → ι → ℤ) {i : β}
    (he : ¬ ∃ j, ρ j = i) (e : β ⊕ α → ℤ) :
    baseCoefficient a b ρ i e = if e = Pi.single (.inl i) 1 then 1 else 0 := by
  by_cases h : ∃ k, baseExp ρ i k = e
  · obtain ⟨k,rfl⟩ := h
    rw [base_at,base_trivial a b he,coeff_one]
    simp [baseExp,(ordinaryExp_inj ρ).eq_iff' (map_zero (ordinaryExp ρ))]
  have hh : e ≠ Pi.single (.inl i) 1 := fun eq => h ⟨0,by simp [eq,baseExp]⟩
  simp [baseCoefficient,h,hh]

end MirrorPeriods.AS

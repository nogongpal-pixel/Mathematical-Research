import K3.SelfDual
import K3.Hall

/-! Reduction of global contact uniqueness to uniqueness within each facet.
A coordinate tie can put a single contact and its reflection in distinct
facets. Moving toward the reflection and correcting the minimum coordinate
produces a second contact in the original facet. -/

noncomputable section
open Posture
namespace K3.FoldContact
open K3.Localization Convergence

def SameFace : Prop :=
  ∀ {x a b : Boundary} {i : Fin 4}, (x,a) ∈ contact → (x,b) ∈ contact →
    a i = 0 → b i = 0 → a = b

variable {x y : Boundary} {i j l : Fin 4} {r : ℝ}

theorem max_pos (hi : ∀ k, x k ≤ x i) : 0 < x i := by
  have hs := x.sum_eq_one
  rw [Fin.sum_univ_four] at hs
  linarith only [hs,hi 0,hi 1,hi 2,hi 3]

theorem tie (hc : (x,y) ∈ contact) (hi : ∀ k, x k ≤ x i) (hiy : 0 < y i)
    (hj : y j = 0) : x j = x i := by
  have h := contact_order hc i j
  rw [hj,sub_zero] at h
  exact le_antisymm (hi j) (sub_nonpos.mp (nonpos_of_mul_nonpos_left h hiy))

theorem swap_fix (h : x j = x i) : Equiv.swap i j • x = x := by
  apply SimplexBoundary.ext
  intro k
  rw [SimplexBoundary.smul_apply,Equiv.swap_inv]
  by_cases hki : k = i
  · rw [hki,Equiv.swap_apply_left,h]
  by_cases hkj : k = j
  · rw [hkj,Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem positive_off (h : SameFace) (hc : (x,y) ∈ contact) (he : x j = x i)
    (hi : 0 < y i) (hj : y j = 0) (k : Fin 4) (hk : k ≠ j) : 0 < y k := by
  by_cases hki : k = i
  · rwa [hki]
  by_contra! hn
  have hz := le_antisymm hn (y.nonneg k)
  have hs := contact_smul (Equiv.swap i j) hc
  rw [swap_fix he] at hs
  have heq := h hc hs hz (by
    rw [SimplexBoundary.smul_apply,Equiv.swap_inv,
      Equiv.swap_apply_of_ne_of_ne hki hk,hz])
  have heq' := congrArg (fun z : Boundary => z i) heq
  change y i = (Equiv.swap i j • y : Boundary) i at heq'
  rw [SimplexBoundary.smul_apply,Equiv.swap_inv,Equiv.swap_apply_left,hj] at heq'
  exact hi.ne' heq'

def folded (y : Boundary) (i j l : Fin 4) (r : ℝ) : Ambient :=
  fun k => y k + (if k = j then r else 0) - (if k = i then r else 0)
    - r + (if k = l then 4*r else 0)

theorem sum_folded (y : Boundary) (i j l : Fin 4) (r : ℝ) :
    ∑ k, folded y i j l r k = 1 := by
  simp [folded,Finset.sum_add_distrib,Finset.sum_sub_distrib,y.sum_eq_one]

theorem folded_j (hji : j ≠ i) (hjl : j ≠ l) (hj : y j = 0) :
    folded y i j l r j = 0 := by simp [folded,hji,hjl,hj]

theorem folded_i (hji : j ≠ i) (hil : i ≠ l) :
    folded y i j l r i = y i - 2*r := by simp [folded,hji.symm,hil]; ring

theorem folded_valid (hji : j ≠ i) (hjl : j ≠ l) (hj : y j = 0)
    (hr : 0 < r) (hmin : ∀ k, k ≠ j → 2*r ≤ y k) :
    folded y i j l r ∈ simplexBoundary (Fin 4) := by
  refine ⟨⟨fun k => ?_,sum_folded _ _ _ _ _⟩,⟨j,folded_j hji hjl hj⟩⟩
  by_cases hk : k = j
  · rw [hk,folded_j hji hjl hj]
  have h := hmin k hk
  unfold folded
  split_ifs <;> linarith only [hr,h]

theorem pairing_folded {z : Boundary} (hz : (z : Ambient) = folded y i j l r)
    (q : Boundary) :
    pairing q z = pairing q y + 2*r*(q j - q i - 1 + 4*q l) := by
  unfold pairing
  rw [hz]
  simp only [folded,mul_add,mul_sub,mul_ite,mul_zero,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp [← Finset.sum_mul, q.sum_eq_one]
  ring

/-- The correction term is least for x since x vanishes at the coordinate l.
The only other cost change can be controlled by also testing the coordinate
reflection of the competitor q. -/
theorem folded_contact {z : Boundary} (hz : (z : Ambient) = folded y i j l r)
    (hc : (x,y) ∈ contact) (he : x j = x i) (hl : x l = 0) (hj : y j = 0)
    (hr : 0 < r) (hri : r ≤ y i) : (x,z) ∈ contact := by
  intro q
  have h0 : objective x y ≤ objective q y := hc q
  have h1 : objective x y ≤ objective (Equiv.swap i j • q) y := hc _
  change objective x z ≤ objective q z
  rw [objective,objective, pairing_folded hz, pairing_folded hz, he, hl]
  unfold objective at h0 h1
  rw [limit_smul] at h1
  have hs := swap_pairing q y i j
  rw [hj] at hs
  have hp := mul_nonneg hr.le (q.nonneg l)
  rcases le_total (q i) (q j) with hq | hq
  · linarith only [hp,h0,mul_nonneg hr.le (sub_nonneg.mpr hq)]
  · linarith only [hp,h1,hs,mul_nonneg (sub_nonneg.mpr hri) (sub_nonneg.mpr hq)]

theorem zero_of_max (h : SameFace) (hc : (x,y) ∈ contact) (hi : ∀ k, x k ≤ x i) :
    y i = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (y.nonneg i) (Ne.symm hn)
  obtain ⟨j,hj⟩ := y.exists_eq_zero
  have he := tie hc hi hp hj
  have hji : j ≠ i := by rintro rfl; exact hn hj
  obtain ⟨l,hl⟩ := x.exists_eq_zero
  have hxi := max_pos hi
  have hil : i ≠ l := by rintro rfl; exact hxi.ne' hl
  have hjl : j ≠ l := by rintro rfl; exact hxi.ne' (he.symm.trans hl)
  have hm : (Finset.univ.erase j).Nonempty := ⟨i,Finset.mem_erase.mpr
    ⟨hji.symm,Finset.mem_univ _⟩⟩
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image _ y hm
  let r := y b / 2
  have hr : 0 < r := half_pos (positive_off h hc he hp hj b (Finset.mem_erase.mp hb).1)
  have hmin' (k : Fin 4) (hk : k ≠ j) : 2*r ≤ y k := by
    dsimp [r]
    linarith only [hmin k (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ _⟩)]
  let z : Boundary := SimplexBoundary.mk _ (folded_valid hji hjl hj hr hmin')
  have hz : (z : Ambient) = folded y i j l r := rfl
  have hri : r ≤ y i := by linarith only [hr,hmin' i hji.symm]
  have heq : y = z := h hc (folded_contact hz hc he hl hj hr hri) hj (folded_j hji hjl hj)
  have hei : y i = folded y i j l r i := congrArg (fun q : Boundary => q i) heq
  rw [folded_i hji hil] at hei
  linarith only [hr,hei]

theorem unique (h : SameFace) {x a b : Boundary} (ha : (x,a) ∈ contact)
    (hb : (x,b) ∈ contact) : a = b := by
  obtain ⟨i,hi⟩ := Finite.exists_max x
  exact h ha hb (zero_of_max h ha hi) (zero_of_max h hb hi)


/-- Choosing a contact requires no regularity hypothesis. Uniqueness makes
the choice involutive and continuous. -/
def partner (x : Boundary) := Classical.choose (contact_left x)

theorem partner_contact (x : Boundary) : (x,partner x) ∈ contact :=
  Classical.choose_spec (contact_left x)

theorem partner_iff (h : SameFace) (x y : Boundary) :
    (x,y) ∈ contact ↔ partner x = y :=
  ⟨fun hc => unique h (partner_contact x) hc, by rintro rfl; exact partner_contact x⟩

theorem involutive (h : SameFace) : Function.Involutive partner :=
  fun x => (partner_iff h _ _).mp (contact_symm (partner_contact x))

theorem graph_eq (h : SameFace) : Function.graph partner = contact := by
  ext ⟨x,y⟩
  exact (partner_iff h x y).symm

theorem continuous_partner (h : SameFace) : Continuous partner :=
  continuous_of_isClosed_graph (by rw [graph_eq h]; exact contact_closed)

def homeo (h : SameFace) : Boundary ≃ₜ Boundary where
  toFun := partner
  invFun := partner
  left_inv := involutive h
  right_inv := involutive h
  continuous_toFun := continuous_partner h
  continuous_invFun := continuous_partner h

theorem contact_iff (h : SameFace) (x y : Boundary) :
    (x,y) ∈ contact ↔ homeo h x = y := partner_iff h x y

theorem homeo_graph (h : SameFace) : Function.graph (homeo h) = contact := graph_eq h

theorem homeo_involutive (h : SameFace) : Function.Involutive (homeo h) := involutive h

open MeasureTheory Set

local instance foldCard : Fact (3 ≤ Fintype.card (Fin 4)) := ⟨by decide⟩

theorem measure_preserving (h : SameFace) : MeasurePreserving (homeo h) μ μ := by
  have hm := (homeo h).continuous.measurable
  refine ⟨hm,?_⟩
  ext A ha
  rw [Measure.map_apply hm ha]
  apply le_antisymm
  · apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
    change μ.real (homeo h ⁻¹' A) ≤ μ.real A
    apply Hall.mass_measurable (hm ha)
    intro y hy x hc
    rw [← (contact_iff h _ _).mp (contact_symm hc)]
    exact hy
  · apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mp
    apply Hall.mass_measurable ha
    intro y hy x hc
    change homeo h x ∈ A
    rw [(contact_iff h _ _).mp hc]
    exact hy

theorem homeo_smul (h : SameFace) (σ : Equiv.Perm (Fin 4)) (x : Boundary) :
    homeo h (σ • x) = σ • homeo h x :=
  (contact_iff h _ _).mp (contact_smul σ (partner_contact x))

theorem eq_of_eq (h : SameFace) (hc : (x,y) ∈ contact) (he : x j = x i) : y j = y i := by
  have hs := contact_smul (Equiv.swap i j) hc
  rw [swap_fix he] at hs
  have hh := congrArg (fun z : Boundary => z i) (unique h hs hc)
  change (Equiv.swap i j • y : Boundary) i = y i at hh
  rwa [SimplexBoundary.smul_apply,Equiv.swap_inv,Equiv.swap_apply_left] at hh

theorem zero_iff_max (h : SameFace) (hc : (x,y) ∈ contact) (i : Fin 4) :
    y i = 0 ↔ ∀ j, x j ≤ x i := by
  refine ⟨?_,zero_of_max h hc⟩
  intro hi
  obtain ⟨j,hj⟩ := Finite.exists_max x
  have he : x j = x i := eq_of_eq h (contact_symm hc) ((zero_of_max h hc hj).trans hi.symm)
  exact fun k => (hj k).trans_eq he

theorem strict_order (h : SameFace) (hc : (x,y) ∈ contact) (hij : x i < x j) :
    y j < y i := by
  have hp := contact_order hc j i
  apply lt_of_le_of_ne (sub_nonpos.mp (nonpos_of_mul_nonpos_right hp (sub_pos.mpr hij)))
  exact fun he => hij.ne' (eq_of_eq h (contact_symm hc) he)

end K3.FoldContact

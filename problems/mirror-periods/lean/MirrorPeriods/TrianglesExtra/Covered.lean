module

public import MirrorPeriods.TrianglesExtra.Folded

/-!
# Reduction at minus one of a finite prefix of columns
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- All columns up to and including k. -/
def front (k : ℕ) (f : LP) : LP :=
  ⟨f.coeff.filter (fun u => u.1 ≤ (k:ℤ))⟩

def Reduced (f g : LP) : Prop := Level ex 0 g ∧ bin ey ∣ f-g

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
theorem needs_antitone (L : Multiset ℕ) : Antitone (needs L) := by
  intro i j hij
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
  rw [needs_cons,needs_cons]
  omega

theorem front_coeff (k : ℕ) (f : LP) (u : V) :
    (front k f).coeff u = if u.1 ≤ (k:ℤ) then f.coeff u else 0 := by
  exact Finsupp.filter_apply _ _ _

theorem front_col (k : ℕ) (f : LP) (i : ℤ) :
    cut ex i (front k f) = if i ≤ (k:ℤ) then cut ex i f else 0 := by
  apply ext_coeff
  intro u
  by_cases h : u.1 = i
  · split <;> simp_all [front_coeff,cut_coeff]
  split <;> simp [cut_coeff,h]

theorem front_row (k : ℕ) (f : LP) (i : ℤ) : cut ey i (front k f) = front k (cut ey i f) := by
  apply ext_coeff
  intro u
  rw [cut_coeff,front_coeff,front_coeff,cut_coeff]
  split_ifs <;> rfl

theorem front_eq (h : ∀ u ∈ f.coeff.support, u.1 ≤ (k:ℤ)) : front k f = f := by
  apply ext_coeff
  intro u
  rw [front_coeff]
  split
  · rfl
  exact (not_ne_iff.mp (fun e => ‹¬_› (h _ (Finsupp.mem_support_iff.mpr e)))).symm

@[simp] theorem front_zero (k : ℕ) : front k 0 = 0 := by
  exact front_eq (by simp)

@[simp] theorem front_one (k : ℕ) : front k 1 = 1 := by
  apply front_eq
  intro u hu
  have h := level_one ex u hu
  rw [ex_height] at h
  omega

theorem Folded.front (h : Folded a b w L R f) (k : ℕ) :
    Vanish ex (needs L k) (ZM.front k f) := by
  rw [vanish_layers]
  intro i
  rw [front_col]
  split
  case isFalse => exact Vanish.zero _ _
  by_cases hi : i < 0
  · rw [h.xzero _ hi]; exact Vanish.zero _ _
  lift i to ℕ using not_lt.mp hi
  have he := h.orders i
  rw [zero_add] at he
  exact he.mono (by exact_mod_cast needs_antitone L (show i ≤ k by omega))

theorem reduced_exists (f : LP) : ∃ g, Reduced f g := by
  exact remainder (show det ex ey = 1 by decide) f

theorem Reduced.unique (h₁ : Reduced f g) (h₂ : Reduced f h) : g = h := by
  have hd := dvd_sub h₂.2 h₁.2
  rw [sub_sub_sub_cancel_left] at hd
  have hl : Level ex 0 (g-h) := by simpa [sub_eq_add_neg] using h₁.1.add h₂.1.neg
  exact sub_eq_zero.mp (not_ne_iff.mp (fun he => hl.not_dvd (by decide : det ex ey = 1) he hd))

theorem Reduced.vanish (h : Reduced f g) (hf : Vanish ex d f) : Vanish ex d g := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv,hd⟩ := reduced_exists u
  have hr : Reduced f (bin ex^d.toNat*v) := by
    refine ⟨by simpa only [zero_add] using ((level_bin ex).pow d.toNat).mul hv,?_⟩
    rw [hu,← mul_sub]
    exact dvd_mul_of_dvd_right hd _
  exact ⟨v,h.unique hr⟩

theorem Reduced.row (h : Reduced f g) (i : ℤ) : Reduced (cut ey i f) (cut ey i g) := by
  constructor
  · intro u hu; exact h.1 _ (cut_support.mp hu).1
  obtain ⟨v,hv⟩ := h.2
  rw [← map_sub,hv,cut_mul (level_bin ey),sub_zero]
  exact dvd_mul_right _ _

theorem Reduced.zero (h : Reduced f g) (hf : bin ey ∣ f) : g = 0 := by
  exact h.unique ⟨by simp [Level],by simpa using hf⟩

theorem Reduced.one (h : Reduced f g) (hf : f = 1) : g = 1 := by
  exact h.unique ⟨level_one ex,by simp [hf]⟩

theorem Folded.constant (h : Folded a b w L R f) (hr : Reduced (ZM.front k f) g) :
    cut ey 0 g = 1 := by
  apply (hr.row _).one
  rw [front_row,h.bottom,front_one]

theorem Folded.nonnegative (h : Folded a b w L R f) (hr : Reduced (ZM.front k f) g) :
    low ey 0 g := by
  intro i hi
  apply (hr.row _).zero
  rw [front_row,h.yzero _ hi,front_zero]
  exact dvd_zero _

theorem Folded.reduced_top (h : Folded a b w L R f) (hr : Reduced (ZM.front k f) g) :
    low (-ey) (-(a:ℤ)) g := by
  intro i hi
  rw [cut_neg]
  apply (hr.row _).zero
  rw [front_row,← cut_neg,h.high _ hi,front_zero]
  exact dvd_zero _

theorem Folded.absent (h : Folded a b w L R f) (hr : Reduced (ZM.front k f) g)
    (hl : 0 < l) (hh : roof b w R l ≤ (k:ℤ)) : cut ey l g = 0 := by
  apply (hr.row _).zero
  rw [front_row,front_eq]
  · exact h.vanish _ (by omega)
  intro u hu
  have hx := (h.cap l).le hu
  rw [neg_height,ex_height] at hx
  omega

def band (a b w : ℕ) (R : Multiset ℕ) (k : ℕ) :=
  (Icc 1 a).filter (fun i => (k:ℤ) < roof b w R i)

theorem Folded.support (h : Folded a b w L R f) (hr : Reduced (ZM.front k f) g) :
    (vertical g 0).support ⊆ insert 0 (band a b w R k) := by
  intro l hl
  rw [Polynomial.mem_support_iff,vertical_coeff] at hl
  rw [mem_insert]
  by_cases he : l = 0
  · exact Or.inl he
  right
  have hu := Finsupp.mem_support_iff.mpr hl
  have ht := (h.reduced_top hr).le hu
  rw [neg_height,ey_height] at ht
  rw [band,mem_filter,mem_Icc]
  refine ⟨by dsimp at ht; omega,?_⟩
  by_contra! hh
  have hz := h.absent hr (by omega : 0 < l) hh
  have hx : ((0:ℤ),(l:ℤ)) ∈ (cut ey l g).coeff.support := cut_support.mpr ⟨hu,by rw [ey_height]⟩
  simp [hz] at hx

theorem Folded.band_bound (h : Folded a b w L R f) (k : ℕ) :
    needs L k ≤ (band a b w R k).card := by
  obtain ⟨g,hr⟩ := reduced_exists (ZM.front k f)
  have hc : (vertical g 0).coeff 0 ≠ 0 := by
    rw [vertical_coeff]
    have he := congrArg (fun h : LP => h.coeff 0) (h.constant hr)
    simp only [cut_coeff,height_zero,ite_true,coeff_one] at he
    change g.coeff 0 ≠ 0
    simp [he]
  have hd := vertical_dvd (h.nonnegative hr) (hr.vanish (h.front k)) 0
  have hb := (card_le_card (h.support hr)).trans (card_insert_le _ _)
  have hs := sparse hc hd
  omega

end MirrorPeriods.Triangles.ZM

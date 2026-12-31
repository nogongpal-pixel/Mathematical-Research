module

public import MirrorPeriods.TrianglesExtra.Initial
public import Mathlib.RingTheory.Multiplicity

/-!
# Directional width and finite orders of binomial divisibility
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def width (n : V) (f : LP) : ℤ := -H (-n) f - H n f

def ord (n : V) (f : LP) : ℤ := multiplicity (bin n) f

variable {n m u v : V} {f g : LP} {a b i j : ℤ}

@[simp] theorem H_zero (n : V) : H n 0 = 0 := by
  simp [H,slices]

@[simp] theorem width_zero (n : V) : width n 0 = 0 := by
  simp [width]

theorem le_top (n : V) (hu : u ∈ f.coeff.support) : height n u ≤ -H (-n) f := by
  have h := H_le (-n) hu
  rw [neg_height] at h
  omega

theorem width_nonneg (n : V) (f : LP) : 0 ≤ width n f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨u,hu,he⟩ := H_mem n hf
  exact sub_nonneg.mpr (he ▸ le_top n hu)

theorem Level.width_eq (hl : Level n a f) : width n f = 0 := by
  by_cases h : f = 0
  · simp [h]
  have hg : Level (-n) (-a) f := fun u hu => by rw [neg_height,hl _ hu]
  rw [width,(hl.first h).eq,(hg.first h).eq,neg_neg,sub_self]

theorem width_mul (n : V) (hf : f ≠ 0) (hg : g ≠ 0) :
    width n (f*g) = width n f + width n g := by
  simp only [width,H_mul _ hf hg]
  ring

theorem width_pow (n : V) (hf : f ≠ 0) (k : ℕ) :
    width n (f^k) = k*width n f := by
  simp only [width,H_pow _ hf]
  ring

theorem width_dvd (n : V) (hg : g ≠ 0) (h : f ∣ g) : width n f ≤ width n g := by
  obtain ⟨p,rfl⟩ := h
  rw [width_mul n (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact le_add_of_nonneg_right (width_nonneg n p)

theorem width_bin (m n : V) : width m (bin n) = |det m n| := by
  simp only [width, H_bin, neg_det]
  rw [abs_eq_max_neg]
  omega

theorem Prim.dual (hn : Prim n) : ∃ m, det m n = 1 := by
  obtain ⟨m,hm⟩ := hn.tangent
  exact ⟨m,by rwa [tan_height] at hm⟩

theorem bin_bound (h : det m n = 1) (hf : f ≠ 0) {k : ℕ}
    (hk : bin n ^ k ∣ f) : (k:ℤ) ≤ width m f := by
  have he := width_dvd m hf hk
  rwa [width_pow m (bin_ne n),width_bin,h,abs_one,mul_one] at he

theorem finite_order (hn : Prim n) (hf : f ≠ 0) : FiniteMultiplicity (bin n) f := by
  obtain ⟨m,hm⟩ := hn.dual
  refine ⟨(width m f).toNat,?_⟩
  intro h
  have he := bin_bound hm hf h
  omega

theorem not_unit (hn : Prim n) : ¬ IsUnit (bin n) := by
  exact (finite_order hn one_ne_zero).not_isUnit

theorem ord_nonneg (n : V) (f : LP) : 0 ≤ ord n f := by
  exact Nat.cast_nonneg _

theorem ord_pow_bin (hn : Prim n) (k : ℕ) : ord n (bin n ^ k) = k := by
  rw [ord,multiplicity_pow_self (bin_ne n) (not_unit hn)]

def Vanish (n : V) (a : ℤ) (f : LP) := bin n ^ a.toNat ∣ f

theorem vanish_iff (hn : Prim n) (hf : f ≠ 0) : Vanish n a f ↔ a ≤ ord n f := by
  rw [Vanish,ord,(finite_order hn hf).pow_dvd_iff_le_multiplicity]
  omega

theorem Vanish.mono (h : Vanish n a f) (he : b ≤ a) : Vanish n b f := by
  exact dvd_trans (pow_dvd_pow _ (Int.toNat_le_toNat he)) h

theorem Vanish.zero (n : V) (a : ℤ) : Vanish n a 0 := by
  exact dvd_zero _

theorem Vanish.nonpos (h : a ≤ 0) (n : V) (f : LP) : Vanish n a f := by
  simp [Vanish,Int.toNat_of_nonpos h]

theorem Vanish.add (hf : Vanish n a f) (hg : Vanish n a g) : Vanish n a (f+g) := by
  exact dvd_add hf hg

theorem Vanish.mul (hf : Vanish n a f) (hg : Vanish n b g) : Vanish n (a+b) (f*g) := by
  refine dvd_trans (pow_dvd_pow (bin n) (show (a+b).toNat ≤ a.toNat + b.toNat by omega)) ?_
  rw [pow_add]
  exact mul_dvd_mul hf hg

theorem mul_dvd_of_unit {z : LP} (hz : IsUnit z) : z*f ∣ g ↔ f ∣ g := by
  constructor
  · exact dvd_trans (dvd_mul_left _ _)
  intro h
  have ht := mul_dvd_mul (isUnit_iff_dvd_one.mp hz) h
  rwa [one_mul] at ht

theorem vanish_neg : Vanish (-n) a f ↔ Vanish n a f := by
  rw [Vanish,Vanish,bin_neg,mul_pow,mul_dvd_of_unit ((mon_unit _).pow _)]

theorem Vanish.cut (h : Vanish n a f) (i : ℤ) : Vanish n a (cut n i f) := by
  obtain ⟨g,rfl⟩ := h
  rw [cut_mul ((level_bin n).pow _),sub_zero]
  exact dvd_mul_right _ _

theorem vanish_layers : Vanish n a f ↔ ∀ i : ℤ, Vanish n a (cut n i f) := by
  refine ⟨fun h i => h.cut i,?_⟩
  intro h
  rw [split_rows n f]
  exact dvd_sum fun i _ => h i

theorem ord_neg (hn : Prim n) (f : LP) : ord (-n) f = ord n f := by
  by_cases hf : f = 0
  · simp [hf,ord]
  apply le_antisymm
  · rw [← vanish_iff hn hf,← vanish_neg,vanish_iff hn.neg hf]
  rw [← vanish_iff hn.neg hf,vanish_neg,vanish_iff hn hf]

theorem ord_le_width (hm : det m n = 1) (hf : f ≠ 0) : ord n f ≤ width m f := by
  exact bin_bound hm hf (pow_multiplicity_dvd _ _)

end MirrorPeriods.Triangles.ZM

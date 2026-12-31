module

public import MirrorPeriods.TrianglesExtra.Laurent

/-!
# First occupied rows and the multiplicative support function
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def low (n : V) (j : ℤ) (f : LP) := ∀ i, i < j → cut n i f = 0

structure First (n : V) (j : ℤ) (f : LP) : Prop where
  below : low n j f
  atRow : cut n j f ≠ 0

def H (n : V) (f : LP) : ℤ := if h : (slices n f).Nonempty then (slices n f).min' h else 0

def face (n : V) (f : LP) : LP := cut n (H n f) f

variable {n m u v : V} {f g : LP} {a b i j : ℤ}

theorem low_iff : low n a f ↔ ∀ i ∈ slices n f, a ≤ i := by
  constructor
  · intro h i hi
    exact le_of_not_gt fun ht => mem_slices.mp hi (h _ ht)
  intro h i hi
  exact Classical.byContradiction fun hc => hi.not_ge (h _ (mem_slices.mpr hc))

theorem low_support : low n a f ↔ ∀ u ∈ f.coeff.support, a ≤ height n u := by
  rw [low_iff,slices,Finset.forall_mem_image]

theorem low.le (h : low n a f) (hu : u ∈ f.coeff.support) : a ≤ height n u := by
  exact low_support.mp h u hu

theorem low.mono (h : low n a f) (he : b ≤ a) : low n b f := by
  exact fun i hi => h i (hi.trans_le he)

theorem low_zero (n : V) (j : ℤ) : low n j 0 := by
  exact fun i _ => map_zero _

theorem Level.low (h : Level n a f) : low n a f := by
  exact low_support.mpr fun u hu => (h u hu).ge

theorem low.add (hf : low n a f) (hg : low n a g) : low n a (f+g) := by
  intro i hi
  rw [map_add,hf i hi,hg i hi,add_zero]

theorem First.ne (hf : First n a f) : f ≠ 0 := by
  intro h
  exact hf.atRow (by rw [h,map_zero])

theorem First.unique (hf : First n a f) (hg : First n b f) : a = b := by
  exact le_antisymm (low_iff.mp hf.below _ (mem_slices.mpr hg.atRow))
    (low_iff.mp hg.below _ (mem_slices.mpr hf.atRow))

theorem first (n : V) (hf : f ≠ 0) : First n (H n f) f := by
  have hs : (slices n f).Nonempty := by
    by_contra h
    apply hf
    rw [split_rows n f, not_nonempty_iff_eq_empty.mp h, sum_empty]
  rw [H,dite_eq_left hs]
  exact ⟨low_iff.mpr fun i hi => min'_le _ i hi,mem_slices.mp (min'_mem _ _)⟩

theorem First.eq (hf : First n a f) : H n f = a := by
  exact (first n hf.ne).unique hf

theorem First.face_eq (hf : First n a f) : face n f = cut n a f := by
  rw [face,hf.eq]

theorem low_H (n : V) (f : LP) : low n (H n f) f := by
  by_cases h : f = 0
  · subst f; exact low_zero _ _
  exact (first n h).below

theorem le_H (h : f ≠ 0) : a ≤ H n f ↔ low n a f := by
  exact ⟨(low_H n f).mono,fun he => low_iff.mp he _ (mem_slices.mpr (first n h).atRow)⟩

theorem H_le (n : V) (hu : u ∈ f.coeff.support) : H n f ≤ height n u := by
  exact (low_H n f).le hu

theorem face_ne (n : V) (h : f ≠ 0) : face n f ≠ 0 := by
  exact (first n h).atRow

theorem H_mem (n : V) (hf : f ≠ 0) : ∃ u ∈ f.coeff.support, height n u = H n f := by
  exact mem_image.mp (mem_slices.mpr (first n hf).atRow)

theorem layer_mul (n : V) (f g : LP) (k : ℤ) :
    cut n k (f*g) = ∑ i ∈ slices n f, cut n i f * cut n (k-i) g := by
  conv_lhs => rw [split_rows n f, sum_mul, map_sum]
  exact sum_congr rfl fun i _ => cut_mul (cut_level n i f) _ _

theorem low.mul (hf : low n a f) (hg : low n b g) : low n (a+b) (f*g) := by
  intro k hk
  rw [layer_mul]
  refine sum_eq_zero ?_
  intro i hi
  have he := low_iff.mp hf i hi
  rw [hg _ (by omega),mul_zero]

theorem first_product (hf : low n a f) (hg : low n b g) :
    cut n (a+b) (f*g) = cut n a f * cut n b g := by
  rw [layer_mul, sum_eq_single a]
  · rw [add_sub_cancel_left]
  · intro j hj hne
    have he := low_iff.mp hf j hj
    rw [hg _ (by omega),mul_zero]
  intro h
  rw [not_ne_iff.mp (mt mem_slices.mpr h),zero_mul]

theorem First.mul (hf : First n a f) (hg : First n b g) : First n (a+b) (f*g) := by
  refine ⟨hf.below.mul hg.below,?_⟩
  rw [first_product hf.below hg.below]
  exact mul_ne_zero hf.atRow hg.atRow

theorem H_mul (n : V) (hf : f ≠ 0) (hg : g ≠ 0) : H n (f*g) = H n f + H n g := by
  exact ((first n hf).mul (first n hg)).eq

theorem face_mul (n : V) (hf : f ≠ 0) (hg : g ≠ 0) : face n (f*g) = face n f * face n g := by
  rw [face,H_mul n hf hg,first_product (low_H n f) (low_H n g)]
  rfl

theorem Level.first (hl : Level n a f) (hf : f ≠ 0) : First n a f := by
  exact ⟨hl.low,by rwa [hl.cut_eq]⟩

theorem Level.face_eq (hl : Level n a f) : face n f = f := by
  by_cases h : f = 0
  · simp [face,h]
  rw [(hl.first h).face_eq,hl.cut_eq]

@[simp] theorem H_mon (n u : V) : H n (mon u) = height n u := by
  exact ((level_mon _ _).first (mon_ne _)).eq

@[simp] theorem face_mon (n u : V) : face n (mon u) = mon u := by
  exact (level_mon _ _).face_eq

@[simp] theorem H_one (n : V) : H n 1 = 0 := by
  simpa using H_mon n 0

@[simp] theorem face_one (n : V) : face n 1 = 1 := by
  simpa using face_mon n 0

theorem H_pow (n : V) (hf : f ≠ 0) (k : ℕ) : H n (f^k) = k * H n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,H_mul n (pow_ne_zero _ hf) hf, ih,Nat.cast_succ,add_mul,one_mul]

theorem face_pow (n : V) (hf : f ≠ 0) (k : ℕ) : face n (f^k) = (face n f)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,face_mul n (pow_ne_zero _ hf) hf, ih,pow_succ]

theorem first_add (hf : First n a f) (hg : low n (a+1) g) : First n a (f+g) := by
  refine ⟨hf.below.add (hg.mono (by omega)),?_⟩
  rw [map_add,hg _ (by omega),add_zero]; exact hf.atRow

theorem bin_pos_first (h : 0 < det n m) : First n 0 (bin m) := by
  apply first_add ((level_one _).first one_ne_zero)
  exact (level_mon _ _).low.mono (by rw [height_tan]; omega)

theorem face_bin_pos (h : 0 < det n m) : face n (bin m) = 1 := by
  rw [(bin_pos_first h).face_eq,bin,map_add,(level_one _).cut_eq,cut_monomial,height_tan,ite_eq_right h.ne',add_zero]

theorem H_bin (n m : V) : H n (bin m) = min 0 (det n m) := by
  rcases lt_trichotomy (det n m) 0 with h|h|h
  · have hx := (bin_pos_first (n := n) (m := -m) (by rw [det_neg]; omega)).eq
    rw [bin_neg,H_mul n (mon_ne _) (bin_ne _), H_mon,height_neg,height_tan] at hx
    omega
  · have he : Level n 0 (mon (tan m)) := by simpa [h] using level_mon n (tan m)
    rw [bin,((level_one n |>.add he).first (bin_ne m)).eq,h,min_self]
  rw [(bin_pos_first h).eq,min_eq_left h.le]

end MirrorPeriods.Triangles.ZM

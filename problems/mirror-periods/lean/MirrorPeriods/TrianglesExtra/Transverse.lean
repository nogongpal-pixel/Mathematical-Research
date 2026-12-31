module

public import MirrorPeriods.TrianglesExtra.Filtration

/-!
# The initial Laurent polynomial in each unaffected direction
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem cut_comm (n m : V) (i j : ℤ) (f : LP) :
    cut m i (cut n j f) = cut n j (cut m i f) := by
  apply ext_coeff
  intro u
  simp only [cut_coeff]
  split_ifs <;> rfl

theorem low.cut (h : low m a f) (n : V) (j : ℤ) : low m a (cut n j f) := by
  intro i hi
  rw [cut_comm,h i hi,map_zero]

theorem low_of_cuts (n : V) (h : ∀ j, low m a (cut n j f)) : low m a f := by
  intro i hi
  apply cut_ext n
  intro j
  rw [cut_comm,h j i hi,map_zero]

theorem H_bin_power (hm : 0 < det m n) (k : ℕ) : H m (bin n ^ k) = 0 := by
  rw [H_pow _ (bin_ne _), H_bin,min_eq_left hm.le,mul_zero]

theorem face_bin_power (hm : 0 < det m n) (k : ℕ) : face m (bin n ^ k) = 1 := by
  rw [face_pow _ (bin_ne _),face_bin_pos hm,one_pow]

theorem Scale.height_transverse (h : Scale n c f g) (hm : 0 < det m n) :
    H m f = H m g := by
  by_cases hf : f = 0
  · rw [hf,h.zero_iff.mp hf]
  have he := congrArg (H m) h.signed
  simpa only [H_mul _ (pow_ne_zero _ (bin_ne _)) hf,
    H_mul _ (pow_ne_zero _ (bin_ne _)) (h.ne hf), H_bin_power hm,zero_add] using he

theorem Scale.transfer_low (h : Scale n c f g) (hm : 0 < det m n) (hl : low m a f) : low m a g := by
  by_cases hf : f = 0
  · rw [h.zero_iff.mp hf]; exact low_zero _ _
  rw [← le_H (h.ne hf),← h.height_transverse hm,le_H hf]
  exact hl

theorem cut_bin_power (hm : 0 < det m n) (hl : low m a f) (k : ℕ) :
    cut m a (bin n ^ k * f) = cut m a f := by
  have hh := first_product (low_H m (bin n^k)) hl
  rw [← face, face_bin_power hm, H_bin_power hm, zero_add,one_mul] at hh
  exact hh

theorem Scale.row (h : Scale n c f g) (hm : 0 < det m n) (hl : low m a f) :
    cut m a f = cut m a g := by
  rw [← cut_bin_power hm hl c.toNat,h.signed,cut_bin_power hm (h.transfer_low hm hl)]

theorem Move.transfer_low (h : Move n c p f g) (hm : 0 < det m n) (hl : low m a f) : low m a g := by
  exact low_of_cuts n fun j => (h j).transfer_low hm (hl.cut n j)

theorem Move.row (h : Move n c p f g) (hm : 0 < det m n) (hl : low m a f) :
    cut m a f = cut m a g := by
  apply cut_ext n
  intro j
  rw [cut_comm m n,cut_comm m n]
  exact (h j).row hm (hl.cut n j)

theorem Move.height_transverse (h : Move n c p f g) (hm : 0 < det m n) : H m f = H m g := by
  by_cases hf : f = 0
  · subst f; rw [h.unique (Move.zero _ _ _)]
  exact le_antisymm ((le_H (h.ne hf)).mpr (h.transfer_low hm (low_H m f)))
    ((le_H hf).mpr (h.symm.transfer_low hm (low_H m g)))

theorem Move.face_transverse (h : Move n c p f g) (hm : 0 < det m n) :
    face m f = face m g := by
  rw [face,face,← h.height_transverse hm]
  exact h.row hm (low_H m f)

end MirrorPeriods.Triangles.ZM

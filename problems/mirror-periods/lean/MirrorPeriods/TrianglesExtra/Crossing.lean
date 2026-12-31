module

public import MirrorPeriods.TrianglesExtra.Windows
public import Mathlib.Data.Rat.Lemmas

/-!
# Supporting edges across integer height cuts
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def spanGaps (n : V) (f : LP) := Ico (H n f) (-H (-n) f)

def crosses (n m : V) (f : LP) (j : ℤ) : Prop := j ∈ spanGaps n (face m f)

def slope (n k u v : V) : ℚ :=
  ((height k u - height k v : ℤ) : ℚ) / ((height n v - height n u : ℤ) : ℚ)

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

variable {x y k : V}

theorem cut_support : u ∈ (cut n j f).coeff.support ↔ u ∈ f.coeff.support ∧ height n u = j := by
  simp only [Finsupp.mem_support_iff,cut_coeff]
  split <;> simp_all

theorem face_support : u ∈ (face n f).coeff.support ↔ u ∈ f.coeff.support ∧ height n u = H n f := by
  exact cut_support

theorem gap_iff (hf : f ≠ 0) : j ∈ spanGaps n f ↔
    (∃ u ∈ f.coeff.support, height n u ≤ j) ∧ (∃ v ∈ f.coeff.support, j < height n v) := by
  rw [spanGaps,mem_Ico]
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain ⟨u,hu,he⟩ := H_mem n hf
    obtain ⟨v,hv,he'⟩ := H_mem (-n) hf
    rw [neg_height] at he'
    exact ⟨⟨u,hu,by omega⟩,v,hv,by omega⟩
  rintro ⟨⟨u,hu,he⟩,v,hv,he'⟩
  exact ⟨(H_le n hu).trans he,he'.trans_le (le_top n hv)⟩

theorem gap_size (n : V) (f : LP) : ((spanGaps n f).card:ℤ) = width n f := by
  exact Int.card_Ico_of_le _ _ (sub_nonneg.mp (width_nonneg n f))

theorem slope_iff (k : V) (hu : height n u < height n v) (hx : height n x < height n y) :
    slope n k u v ≤ slope n k x y ↔
      (height k u - height k v) * (height n y - height n x) ≤
        (height k x - height k y) * (height n v - height n u) := by
  unfold slope
  rw [div_le_div_iff₀ (by exact_mod_cast sub_pos.mpr hu) (by exact_mod_cast sub_pos.mpr hx)]
  norm_cast

theorem saddle (l r : Finset V) (hl : l.Nonempty) (hr : r.Nonempty) (n k : V) :
    ∃ u ∈ l, ∃ v ∈ r, (∀ x ∈ l, slope n k u v ≤ slope n k x v) ∧
      (∀ y ∈ r, ∃ x ∈ l, slope n k x y ≤ slope n k u v) := by
  have hmin : ∀ y, ∃ x ∈ l, ∀ z ∈ l, slope n k x y ≤ slope n k z y :=
    fun y => l.exists_min_image (fun x => slope n k x y) hl
  choose w hw hw' using hmin
  obtain ⟨v,hv,hmax⟩ := r.exists_max_image (fun y => slope n k (w y) y) hr
  exact ⟨_,hw v,v,hv,hw' v,fun y hy => ⟨_,hw y,hmax _ hy⟩⟩

theorem minimizing (k : V) (hd : 0 < det n k) (hf : f ≠ 0) (hj : j ∈ spanGaps n f) :
    ∃ m u v, 0 < det n m ∧ u ∈ f.coeff.support ∧ v ∈ f.coeff.support ∧
      height n u ≤ j ∧ j < height n v ∧ height m u = height m v ∧
      ∀ w ∈ f.coeff.support, height m v ≤ height m w := by
  let l := f.coeff.support.filter (fun x => height n x ≤ j)
  let r := f.coeff.support.filter (fun y => j < height n y)
  obtain ⟨hl,hr⟩ := (gap_iff hf).mp hj
  obtain ⟨u,hu,v,hv,hm,hm'⟩ := saddle l r (filter_nonempty_iff.mpr hl) (filter_nonempty_iff.mpr hr) n k
  obtain ⟨hus,hu'⟩ := mem_filter.mp hu
  obtain ⟨hvs,hv'⟩ := mem_filter.mp hv
  have huv : height n u < height n v := hu'.trans_lt hv'
  let m := (height n v - height n u) • k + (height k u - height k v) • n
  have he (w : V) : height m w = (height n v-height n u)*height k w +
      (height k u - height k v)*height n w := by rw [show m = _ from rfl,add_height,smul_height,smul_height]
  have hp : 0 < det n m := by
    unfold m
    rw [det_add,det_smul,det_smul,det_self,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr huv) hd
  have hleft (x : V) (hx : x ∈ l) : height m v ≤ height m x := by
    have hxv := (mem_filter.mp hx).2.trans_lt hv'
    have hs := (slope_iff k huv hxv).mp (hm x hx)
    rw [he,he]
    linarith only [hs]
  refine ⟨m,u,v,hp,hus,hvs,hu',hv',?_,?_⟩
  · rw [he,he]; ring
  intro y hy
  rcases le_or_gt (height n y) j with h|h
  · exact hleft y (mem_filter.mpr ⟨hy,h⟩)
  obtain ⟨x,hx,hxy⟩ := hm' y (mem_filter.mpr ⟨hy,h⟩)
  have hs := (slope_iff k ((mem_filter.mp hx).2.trans_lt h) huv).mp hxy
  apply (hleft x hx).trans
  rw [he,he]
  linarith only [hs]

theorem crossing_exists (hn : Prim n) (hf : f ≠ 0) (hj : j ∈ spanGaps n f) :
    ∃ m, Prim m ∧ 0 < det n m ∧ crosses n m f j := by
  obtain ⟨k,_,hk⟩ := tangent_normal hn
  obtain ⟨m,u,v,hd,hu,hv,hu',hv',he,hm⟩ := minimizing (-k) (by rw [det_neg,det_flip n k,hk]; omega) hf hj
  have hne : m ≠ 0 := fun e => by simp [e,det] at hd
  obtain ⟨r,w,hr,hw,rfl⟩ := primitive_scale hne
  rw [det_smul] at hd
  rw [smul_height,smul_height] at he
  have huv := mul_left_cancel₀ hr.ne' he
  obtain ⟨z,hz,hz'⟩ := H_mem w hf
  specialize hm z hz
  rw [smul_height,smul_height,hz'] at hm
  have hh := le_antisymm (le_of_mul_le_mul_left hm hr) (H_le w hv)
  refine ⟨w,hw,pos_of_mul_pos_right hd hr.le,(gap_iff (face_ne _ hf)).mpr ?_⟩
  exact ⟨⟨u,face_support.mpr ⟨hu,huv.trans hh⟩,hu'⟩,v,face_support.mpr ⟨hv,hh⟩,hv'⟩

theorem crossing_order (hf : f ≠ 0) (hm : 0 < det n m) (hk : 0 < det n k)
    (h : crosses n m f j) (h' : crosses n k f j) : 0 ≤ det m k := by
  obtain ⟨u,hu,hu'⟩ := ((gap_iff (face_ne m hf)).mp h).1
  obtain ⟨v,hv,hv'⟩ := ((gap_iff (face_ne k hf)).mp h').2
  rw [face_support] at hu hv
  have h₁ := mul_nonneg hk.le (sub_nonneg.mpr (hu.2.trans_le (H_le _ hv.1)))
  have h₂ := mul_nonneg hm.le (sub_nonneg.mpr (hv.2.trans_le (H_le _ hu.1)))
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr (hu'.trans_lt hv'))
  have hi : det m k * (height n v - height n u) =
      det n k * (height m v-height m u) + det n m * (height k u-height k v) := by
    unfold det height
    ring
  rw [hi]
  exact add_nonneg h₁ h₂

theorem crossing_unique (hf : f ≠ 0) (hm : Prim m) (hk : Prim k)
    (hd : 0 < det n m) (he : 0 < det n k) (h : crosses n m f j) (h' : crosses n k f j) :
    m = k := by
  have h₁ := crossing_order hf hd he h h'
  have h₂ := crossing_order hf he hd h' h
  rw [det_flip k m] at h₂
  rcases hk.eq_or_neg hm (by omega) with rfl|rfl
  · rfl
  rw [det_neg] at hd
  omega

theorem gap_subset (hf : f ≠ 0) (n m : V) : spanGaps n (face m f) ⊆ spanGaps n f := by
  intro j hj
  rw [gap_iff (face_ne _ hf)] at hj
  obtain ⟨⟨u,hu,hu'⟩,v,hv,hv'⟩ := hj
  exact (gap_iff hf).mpr ⟨⟨u,(face_support.mp hu).1,hu'⟩,v,(face_support.mp hv).1,hv'⟩

theorem Strip.width_eq {l : ℕ} (hs : Strip m l f) (n : V) : width n f = (l:ℤ) * |det n m| := by
  obtain ⟨u,rfl⟩ := hs
  rw [width_mul n (mon_ne _) (pow_ne_zero _ (bin_ne _)),width_pow _ (bin_ne _),width_bin,
    (level_mon _ _).width_eq,zero_add]

end MirrorPeriods.Triangles.ZM

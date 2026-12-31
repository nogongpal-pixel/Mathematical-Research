module

public import MirrorPeriods.TrianglesExtra.Transform

/-!
# Effect of the substitution on vertical orders and horizontal degrees
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
variable {e q : ℤ}
theorem transform_y_jet (hp : 0 < p) (w : ℕ) : Jet ex p 1 (transform w w (bin (-ex))) := by
  have he : Level ex 0 (bin (-ex)) := by simpa [level_iff,cut_neg] using (level_bin (-ex)).cut_eq
  have hv : Vanish ex (1-p*0) (bin (-ex)) := by
    rw [← vanish_neg]
    simp [Vanish]
  have h := (jet_bin_error (show 0 < det ex ey by decide) hp w).add (he.jet hv)
  rw [transform_y,show bin (-ex) = 1 + mon ey by rw [bin]; rfl] at *
  simpa only [← add_assoc,sub_add_cancel] using h

theorem Fits.cut (hf : Fits w d f) (n : V) (i : ℤ) : Fits w d (ZM.cut n i f) := by
  exact low.cut hf n i

theorem weight_x_pow (w k : ℕ) : H (weightAxis w) (bin ey ^ k) = -(k:ℤ) := by
  rw [H_pow _ (bin_ne _),H_bin]
  simp [weightAxis,ey,det]

theorem weight_y_pow (w k : ℕ) : H (weightAxis w) (bin (-ex) ^ k) = -((k:ℤ)*w) := by
  rw [H_pow _ (bin_ne _),H_bin]
  simp [weightAxis,ex,det]

theorem transform_slice (hf : Fits w d f) (hl : low ex j f) (hp : 0 < p)
    (hv : Vanish ex (q-p*j) f) : Jet ex p q (transform w d f) := by
  let k := (q-p*j).toNat
  obtain ⟨g,hg⟩ := vanish_neg.mpr hv
  change f = bin (-ex)^k * g at hg
  rw [hg] at hf hl ⊢
  have hf' := hf.div (pow_ne_zero _ (bin_ne _)) (weight_y_pow w k)
  have hl' : low ex j g := by
    have h := low_div (pow_ne_zero k (bin_ne (-ex))) hl
    simpa [H_pow _ (bin_ne _),H_bin] using h
  have ht := ((transform_y_jet hp w).pow k).mul ((low_transform hl' w (d-k*w)).jet hp.le)
  have ht' := transform_mul ((fits_y w).pow k) hf'
  rw [add_sub_cancel,transform_pow (fits_y w)] at ht'
  rw [ht']
  exact ht.mono (by unfold k; omega)

theorem Jet.transform (hf : Fits w d f) (hh : Jet ex p q f) (hp : 0 < p) :
    Jet ex p q (ZM.transform w d f) := by
  rw [split_rows ex f,map_sum]
  apply Jet.sum
  intro j _
  exact transform_slice (hf.cut _ _) (cut_level _ _ _).low hp (hh j)

theorem term_high (hi : height ey u = i) (hw : 0 ≤ d + height (weightAxis w) u) :
    low (-ex) (w*i-d) (term w d u) := by
  let k := (d+height (weightAxis w) u).toNat
  have he : (k:ℤ) = d + height (weightAxis w) u := Int.toNat_of_nonneg hw
  have hh := (level_mon (-ex) u).low.mul (low_H (-ex) (bin ey^k))
  rw [neg_height,ex_height,H_pow _ (bin_ne _),H_bin,show min 0 (det (-ex) ey) = -1 by decide,
    he,height_weight] at hh
  have hg : low (-ex) ((w:ℤ)*i-d) (mon u * bin ey^k) := by
    rw [← hi,ey_height]
    convert hh using 1
    ring
  intro j hj
  rw [term,map_smul,hg j hj,smul_zero]

theorem transform_high (hf : Fits w d f) (hl : Level ey i f) :
    low (-ex) (w*i-d) (transform w d f) := by
  intro j hj
  rw [expand f,map_sum,map_sum]
  apply sum_eq_zero
  intro u hu
  rw [map_smul,transform_mon,map_smul,term_high (hl _ hu) (hf.lower hu) j hj,smul_zero]

theorem transform_improved (hf : Fits w d f) (hl : Level ey i f)
    (hv : Vanish ey k f) : low (-ex) (w*i-(d-k)) (transform w d f) := by
  obtain ⟨g,hg⟩ := hv
  rw [Int.toNat_natCast] at hg
  have he : f = bin ey ^ k * cut ey i g := by
    rw [← hl.cut_eq,hg,cut_mul ((level_bin ey).pow _),sub_zero]
  rw [he] at hf ⊢
  have hf' := hf.div (pow_ne_zero _ (bin_ne _)) (weight_x_pow w k)
  have hh := transform_mul ((fits_x w).pow k) hf'
  rw [transform_pow (fits_x w),mul_one,add_sub_cancel,transform_x,one_pow,one_mul] at hh
  rw [hh]
  exact transform_high hf' (cut_level _ _ _)

theorem transform_less (hf : Fits w (d-1) f) : bin ey ∣ transform w d f := by
  rw [expand f,map_sum]
  apply dvd_sum
  intro u hu
  have hh := hf.lower hu
  let k := (d-1+height (weightAxis w) u).toNat
  have he : (d+height (weightAxis w) u).toNat = k+1 := by unfold k; omega
  rw [map_smul,transform_mon,term,he,pow_succ',mul_left_comm]
  exact ⟨_,by rw [← mul_smul_comm,← mul_smul_comm]⟩

end MirrorPeriods.Triangles.ZM

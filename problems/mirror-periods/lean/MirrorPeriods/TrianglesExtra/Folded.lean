module

public import MirrorPeriods.TrianglesExtra.Filtered

/-!
# The support, special boundary and order conditions after substitution
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def roof (b w : ℕ) (R : Multiset ℕ) (i : ℕ) : ℤ := (b:ℤ) - w*i - needs R i

structure Folded (a b w : ℕ) (L R : Multiset ℕ) (g : LP) : Prop where
  bottom : cut ey 0 g = 1
  xzero : low ex 0 g
  yzero : low ey 0 g
  high : low (-ey) (-(a:ℤ)) g
  cap : ∀ i : ℕ, low (-ex) (-roof b w R i) (cut ey i g)
  vanish : ∀ i : ℤ, 0 < i → bin ey ∣ cut ey i g
  orders : Conditions ex 0 L g

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
theorem Triangle.weighted (h : Triangle a b f) (he : b = w*a+1)
    (hu : u ∈ f.coeff.support) : (a:ℤ) * (b + height (weightAxis w) u) ≥ u.2 := by
  have hm := (h.inside u hu).2.2
  have he' : (b:ℤ) = (w:ℤ)*a+1 := by exact_mod_cast he
  rw [height_weight]
  linarith only [hm,congrArg (fun x : ℤ => x*u.2) he']

theorem Triangle.fits (h : Triangle a b f) (s : Sides a b) (he : b = w*a+1) : Fits w b f := by
  apply low_support.mpr
  intro u hu
  have hx := nonneg_of_mul_nonneg_right ((h.inside u hu).2.1.trans (h.weighted he hu)) s.apos
  omega

theorem Triangle.strict (h : Triangle a b f) (s : Sides a b) (he : b = w*a+1)
    (hi : 0 < i) : Fits w ((b:ℤ)-1) (cut ey i f) := by
  apply low_support.mpr
  intro u hu
  obtain ⟨hs,hh⟩ := cut_support.mp hu
  rw [ey_height] at hh
  have hx := pos_of_mul_pos_right ((show 0 < u.2 by omega).trans_le (h.weighted he hs)) s.apos.le
  omega

theorem Triangle.bottom (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f) :
    cut ey 0 f = bin ey ^ b := by
  obtain ⟨u,hu⟩ := hf.edge prim_ey
  rw [h.hor_size s hf] at hu
  have hr := h.Hy s
  have hm := (h.data s hf).axes_full.1
  have hx := (face_bounds h.ne hm).1
  have hy := (cut_level ey (H ey f) f).first (face_ne ey h.ne)
  have h₀ : H ey (face ey f) = H ey f := hy.eq
  rw [hu,H_mul _ (mon_ne _) (pow_ne_zero _ (bin_ne _)),H_mon,H_pow _ (bin_ne _),H_bin,
    ex_height,show min 0 (det ex ey) = 0 by decide,h.Hx s] at hx
  rw [hu,H_mul _ (mon_ne _) (pow_ne_zero _ (bin_ne _)),H_mon,H_pow _ (bin_ne _),H_bin,
    ey_height,det_self,min_self,hr] at h₀
  have he : u = 0 := Prod.ext (by change u.1 = 0; omega) (by change u.2 = 0; omega)
  rwa [face,hr,he,mon_zero,one_mul] at hu

theorem Triangle.folded (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f)
    (he : b = w*a+1) : Folded a b w (parts ex f) (parts ey f) (transform w b f) := by
  have hx : low ex 0 f := (le_H hf.ne).mp (h.Hx s).ge
  have hy : low ey 0 f := (le_H hf.ne).mp (h.Hy s).ge
  have ht : low (-ey) (-(a:ℤ)) f := by
    have hw := h.Wy s
    rw [width,h.Hy s] at hw
    exact (le_H hf.ne).mp (by omega)
  have hfit := h.fits s he
  constructor
  · rw [cut_transform,h.bottom s hf]
    have hh := transform_pow (fits_x w) b
    simpa only [mul_one,transform_x,one_pow] using hh
  · exact low_transform hx _ _
  · intro i hi; rw [cut_transform,hy i hi,map_zero]
  · intro i hi; rw [cut_neg,cut_transform,← cut_neg,ht i hi,map_zero]
  · intro i
    rw [cut_transform,roof,show -((b:ℤ)-w*i-needs (parts ey f) i) =
        w*(i:ℤ)-(b-needs (parts ey f) i) by ring]
    have hv := (hf.profile prim_ey).conditions prim_ey i
    rw [h.Hy s,zero_add] at hv
    exact transform_improved (hfit.cut _ _) (cut_level _ _ _) hv
  · intro i hi
    rw [cut_transform]
    exact transform_less (h.strict s he hi)
  apply conditions_of_jet (parts_pos _ _)
  intro k hk
  have hc := (hf.profile prim_ex).conditions prim_ex
  rw [h.Hx s] at hc
  exact (hc.jet hx (parts_pos _ _) k).transform hfit (by omega)

theorem Realized.folded (h : Realized a b L R) (s : Sides a b) (he : b = w*a+1) :
    ∃ g, Folded a b w L R g := by
  obtain ⟨f,t,hf,rfl,rfl⟩ := h
  exact ⟨_,t.folded s (t.path s hf) he⟩

end MirrorPeriods.Triangles.ZM

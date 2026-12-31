module

public import MirrorPeriods.TrianglesExtra.Dual

/-!
# Reversal of the moving tangent and transport on the negative side
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def tilt (n : V) (p : ℤ) (u : V) : V := u + (p * height n u) • tan n

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

@[simp] theorem height_tilt (n u : V) (p : ℤ) : height n (tilt n p u) = height n u := by
  simp only [tilt,height_add,height_smul,height_tan,det_self,mul_zero,add_zero]

theorem tilt_reverse (n u : V) (p : ℤ) : tilt n (-p) (tilt n p u) = u := by
  rw [tilt,height_tilt,tilt]
  simp [neg_smul]

def shear (n : V) (p : ℤ) : V ≃+ V where
  toFun := tilt n p
  invFun := tilt n (-p)
  left_inv u := tilt_reverse n u p
  right_inv u := by simpa using tilt_reverse n u (-p)
  map_add' u v := by
    simp only [tilt, height_add,mul_add,add_smul]
    exact add_add_add_comm _ _ _ _

theorem shear_dual (n m : V) (p : ℤ) :
    liftNormal (shear n p) m = m - (p * det m n) • n := by
  apply height_ext
  intro u
  rw [lift_height,show (shear n p).symm u = tilt n (-p) u by rfl,tilt]
  simp only [height_add,height_smul,height_tan,sub_height,smul_height]
  ring

@[simp] theorem shear_fixed (n : V) (p : ℤ) : liftNormal (shear n p) n = n := by
  simp [shear_dual]

theorem Level.shear_eq (hl : Level n j f) (p : ℤ) :
    change (shear n p) f = mon ((p*j) • tan n) * f := by
  rw [expand f,map_sum,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [map_smul,change_mon,mul_smul_comm,mon_mul]
  simp only [show shear n p u = tilt n p u by rfl,tilt,hl u hu,add_comm]

theorem Scale.flip_tangent (h : Scale n c f g) :
    Scale (-n) c (mon (c • tan n)*f) g := by
  obtain ⟨i,j,rfl,hij⟩ := h
  refine ⟨i,j,rfl,?_⟩
  rw [bin_neg,mul_pow,mul_pow,mon_pow,mon_pow]
  rw [mul_mul_mul_comm,mon_mul,mul_assoc,hij]
  rw [smul_neg,smul_neg,sub_smul]
  rw [sub_eq_add_neg,neg_add_cancel_left]

def shifted (n : V) (c p : ℤ) (f : LP) : LP :=
  mon (c • tan n) * change (shear n p) f

theorem shifted_row (n : V) (c p j : ℤ) (f : LP) :
    cut n j (shifted n c p f) = mon ((c+p*j) • tan n) * cut n j f := by
  rw [shifted,cut_mul_mon,height_smul,height_tan,det_self,mul_zero,sub_zero]
  have he := change_cut (shear n p) n j f
  rw [shear_fixed] at he
  rw [← he,(cut_level _ _ _).shear_eq,← mul_assoc,mon_mul,add_smul]

theorem Move.reverse_tangent (h : Move n c p f g) :
    Move (-n) c (-p) (shifted n c p f) g := by
  intro j
  rw [cut_neg,cut_neg,shifted_row,neg_mul,← mul_neg]
  exact (h (-j)).flip_tangent

theorem shifted_ne (n : V) (c p : ℤ) (hf : f ≠ 0) : shifted n c p f ≠ 0 := by
  exact mul_ne_zero (mon_ne _) ((map_ne_zero_iff _ (change (shear n p)).injective).mpr hf)

theorem H_translation (u n : V) (hf : f ≠ 0) : H n (mon u * f) = height n u + H n f := by
  rw [H_mul _ (mon_ne _) hf,H_mon]

theorem face_translation (u n : V) (hf : f ≠ 0) :
    face n (mon u * f) = mon u * face n f := by
  rw [face_mul _ (mon_ne _) hf,face_mon]

theorem shear_det (m n : V) (p : ℤ) : det (liftNormal (shear n p) m) n = det m n := by
  rw [shear_dual,sub_eq_add_neg,add_det,neg_det,smul_det,det_self]
  ring

theorem H_shifted (m n : V) (c p : ℤ) (hf : f ≠ 0) :
    H (liftNormal (shear n p) m) (shifted n c p f) = c*det m n+H m f := by
  rw [shifted, H_translation _ _ ((map_ne_zero_iff _ (change _).injective).mpr hf),change_H]
  rw [height_smul,height_tan,shear_det]

theorem face_shifted (m n : V) (c p : ℤ) (hf : f ≠ 0) :
    face (liftNormal (shear n p) m) (shifted n c p f) = shifted n c p (face m f) := by
  rw [shifted, face_translation _ _ ((map_ne_zero_iff _ (change _).injective).mpr hf),change_face]
  rfl

theorem jet_shifted (hm : Prim m) :
    Jet (liftNormal (shear n p) m) q (q*(c*det m n)+t) (shifted n c p f) ↔ Jet m q t f := by
  have he : c*det m n = height (liftNormal (shear n p) m) (c • tan n) := by
    rw [height_smul,height_tan,shear_det]
  rw [shifted,he,translation_jet,change_jet _ hm]

def bend (n : V) (p : ℤ) (m : V) : V :=
  if det m n < 0 then liftNormal (shear n p) m else m

theorem bend_formula (n m : V) (p : ℤ) :
    bend n p m = m + (p * max (det n m) 0) • n := by
  rw [bend,det_flip n m]
  split
  · rw [shear_dual,max_eq_left (by omega),mul_neg,neg_smul,sub_eq_add_neg]
  rw [max_eq_right (by omega),mul_zero,zero_smul,add_zero]

@[simp] theorem bend_det (n m : V) (p : ℤ) : det (bend n p m) n = det m n := by
  rw [bend]; split
  · rw [shear_det]
  rfl

theorem bend_inverse (n m : V) (p : ℤ) : bend n (-p) (bend n p m) = m := by
  rw [bend, bend_det]
  split
  · rename_i h; rw [bend,ite_eq_left h]
    rw [show shear n (-p) = (shear n p).symm by ext u <;> rfl,unlift]
  rename_i h; rw [bend,ite_eq_right h]

def fan (n : V) (p : ℤ) : V ≃ V where
  toFun := bend n p
  invFun := bend n (-p)
  left_inv m := bend_inverse n m p
  right_inv m := by simpa using bend_inverse n m (-p)

theorem Prim.bend (hm : Prim m) (n : V) (p : ℤ) : Prim (bend n p m) := by
  unfold ZM.bend
  split
  · exact hm.lift _
  exact hm

theorem Move.fan_height (h : Move n c p f g) (hf : f ≠ 0) (hd : det m n ≠ 0) :
    H (bend n p m) g = c * min (det m n) 0 + H m f := by
  rw [bend]
  split
  · rename_i hx
    have hp : 0 < det (liftNormal (shear n p) m) (-n) := by rw [det_neg,shear_det]; omega
    rw [← h.reverse_tangent.height_transverse hp,H_shifted _ _ _ _ hf,min_eq_left hx.le]
  rw [min_eq_right (by omega),mul_zero,zero_add, h.height_transverse (show 0 < det m n by omega)]

theorem Move.fan_jet (h : Move n c p f g) (hm : Prim m) (hd : det m n ≠ 0) (hq : 0 < q) :
    Jet (bend n p m) q (q*(c * min (det m n) 0)+t) g ↔ Jet m q t f := by
  rw [bend]
  split
  · rename_i hx
    have hp : 0 < det (liftNormal (shear n p) m) (-n) := by rw [det_neg,shear_det]; omega
    rw [← h.reverse_tangent.transverse_jet hp hq,min_eq_left hx.le,jet_shifted hm]
  rw [min_eq_right (by omega),mul_zero,mul_zero,zero_add]
  exact (h.transverse_jet (by omega) hq t).symm

end MirrorPeriods.Triangles.ZM

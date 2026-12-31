module

public import MirrorPeriods.TrianglesExtra.Transverse

/-!
# Dual lattice coordinates under a unimodular change
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def ex : V := (1,0)
def ey : V := (0,1)

def liftNormal (e : V ≃+ V) (n : V) : V :=
  (height n (e.symm ex), height n (e.symm ey))

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ} {e : V ≃+ V}

@[simp] theorem height_ex (n : V) : height n ex = n.1 := by
  simp [height,ex]

@[simp] theorem height_ey (n : V) : height n ey = n.2 := by
  simp [height,ey]

@[simp] theorem ex_height (u : V) : height ex u = u.1 := by
  rw [height_comm,height_ex]

@[simp] theorem ey_height (u : V) : height ey u = u.2 := by
  rw [height_comm,height_ey]

theorem prim_ex : Prim ex := by
  exact ⟨ex,height_ex _⟩

theorem prim_ey : Prim ey := by
  exact ⟨ey,height_ey _⟩

theorem height_ext (h : ∀ u, height n u = height m u) : n = m := by
  exact Prod.ext (by simpa using h ex) (by simpa using h ey)

theorem axes (v : V) : v = v.1 • ex + v.2 • ey := by
  ext <;> simp [ex,ey]

theorem lift_height (e : V ≃+ V) (n u : V) : height (liftNormal e n) u = height n (e.symm u) := by
  conv_rhs => rw [axes u]
  rw [map_add,map_zsmul,map_zsmul,height_add,height_smul,height_smul]
  simp only [liftNormal,height]
  ring

@[simp] theorem lift_pair (e : V ≃+ V) (n u : V) : height (liftNormal e n) (e u) = height n u := by
  rw [lift_height,e.symm_apply_apply]

@[simp] theorem lift_neg (e : V ≃+ V) (n : V) : liftNormal e (-n) = -liftNormal e n := by
  apply height_ext
  intro u
  rw [lift_height,neg_height,neg_height,lift_height]

@[simp] theorem unlift (e : V ≃+ V) (n : V) : liftNormal e.symm (liftNormal e n) = n := by
  apply height_ext
  intro u
  simp [lift_height]

@[simp] theorem relift (e : V ≃+ V) (n : V) : liftNormal e (liftNormal e.symm n) = n := by
  exact unlift e.symm n

theorem lift_injective (e : V ≃+ V) : Function.Injective (liftNormal e) := by
  exact Function.LeftInverse.injective (unlift e)

def normalEquiv (e : V ≃+ V) : V ≃ V := by
  exact ⟨liftNormal e,liftNormal e.symm,unlift e,relift e⟩

theorem Prim.lift (hn : Prim n) (e : V ≃+ V) : Prim (liftNormal e n) := by
  obtain ⟨u,hu⟩ := hn
  exact ⟨e u,by rwa [lift_pair]⟩

theorem Prim.image (hn : Prim n) (e : V ≃+ V) : Prim (e n) := by
  obtain ⟨u,hu⟩ := hn
  exact ⟨liftNormal e u,by rw [height_comm,lift_pair,height_comm,hu]⟩

theorem tan_image (e : V ≃+ V) (hn : Prim n) :
    e (tan n) = tan (liftNormal e n) ∨ e (tan n) = -tan (liftNormal e n) := by
  apply (hn.lift e).tangent.eq_or_neg (hn.tangent.image e)
  rw [det_tan,height_comm,lift_pair,height_tan,det_self,neg_zero]

def change (e : V ≃+ V) : LP ≃ₐ[ℂ] LP := AddMonoidAlgebra.domCongr ℂ ℂ e

theorem change_coeff (e : V ≃+ V) (f : LP) (u : V) : (change e f).coeff u = f.coeff (e.symm u) := by
  exact AddMonoidAlgebra.coeff_domCongr e f u

@[simp] theorem change_mon (e : V ≃+ V) (u : V) : change e (mon u) = mon (e u) := by
  exact AddMonoidAlgebra.domCongr_single e _ _

@[simp] theorem change_inverse (e : V ≃+ V) (f : LP) : change e.symm (change e f) = f := by
  rw [change,change,← AddMonoidAlgebra.domCongr_symm, AlgEquiv.symm_apply_apply]

theorem change_cut (e : V ≃+ V) (n : V) (j : ℤ) (f : LP) :
    change e (cut n j f) = cut (liftNormal e n) j (change e f) := by
  apply ext_coeff
  intro u
  simp [change_coeff,cut_coeff,lift_height]

theorem change_rows (e : V ≃+ V) (n : V) (f : LP) :
    slices (liftNormal e n) (change e f) = slices n f := by
  ext j
  rw [mem_slices,mem_slices,← change_cut]
  simp

theorem change_H (e : V ≃+ V) (n : V) (f : LP) :
    H (liftNormal e n) (change e f) = H n f := by
  simp [H,change_rows]

theorem change_face (e : V ≃+ V) (n : V) (f : LP) :
    face (liftNormal e n) (change e f) = change e (face n f) := by
  rw [face,face,change_H,change_cut]

theorem change_vanish (hn : Prim n) (h : Vanish n t f) (e : V ≃+ V) :
    Vanish (liftNormal e n) t (change e f) := by
  have hd := map_dvd (change e) h
  rw [map_pow,bin,map_add,map_one,change_mon] at hd
  rcases tan_image e hn with ht|ht
  · rw [ht] at hd; exact hd
  rw [ht, ← tan_neg] at hd
  exact vanish_neg.mp hd

theorem Jet.change_of_basis (h : Jet n q t f) (hn : Prim n) (e : V ≃+ V) :
    Jet (liftNormal e n) q t (change e f) := by
  intro j
  rw [← change_cut]
  exact change_vanish hn (h j) e

theorem change_jet (e : V ≃+ V) (hn : Prim n) :
    Jet (liftNormal e n) q t (change e f) ↔ Jet n q t f := by
  refine ⟨fun h => ?_,fun h => h.change_of_basis hn e⟩
  simpa using h.change_of_basis (hn.lift e) e.symm

theorem translation_jet (u : V) : Jet n q (q*height n u + t) (mon u*f) ↔ Jet n q t f := by
  refine ⟨fun h => ?_, (jet_mon n u q).mul⟩
  have hh := (jet_mon n (-u) q).mul h
  simpa [← mul_assoc,← add_assoc] using hh

theorem change_bin (hn : Prim n) (e : V ≃+ V) :
    ∃ u, change e (bin n) = mon u * bin (liftNormal e n) := by
  rw [bin,map_add,map_one,change_mon]
  rcases tan_image e hn with ht|ht
  · exact ⟨0,by rw [mon_zero,one_mul,ht,bin]⟩
  exact ⟨-tan (liftNormal e n),by rw [ht,← bin_neg,bin,tan_neg]⟩

end MirrorPeriods.Triangles.ZM

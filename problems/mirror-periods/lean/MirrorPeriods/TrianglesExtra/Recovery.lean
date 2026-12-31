module

public import MirrorPeriods.TrianglesExtra.Faces

/-!
# Recovering a triangular polynomial from its three profiles
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

/-- Realization by a polynomial in the original fixed coordinates. -/
def Realized (a b : ℕ) (L R : Multiset ℕ) :=
  ∃ f, Triangle a b f ∧ ZeroMutable f ∧ parts ex f = L ∧ parts ey f = R

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}

theorem Data.lp (h : Data a b f L R) : Positive L := by
  rw [← h.vertical]
  exact parts_pos _ _

theorem Data.rp (h : Data a b f L R) : Positive R := by
  rw [← h.horizontal]
  exact parts_pos _ _

theorem Data.translate (h : Data a b f L R) (u : V) : Data a b (mon u*f) L R := by
  refine ⟨h.path.translate _,h.frame.translate h.path _,?_,?_,?_,h.left,h.right⟩
  · rw [h.path.parts_translation,h.vertical]
  · rw [h.path.parts_translation,h.horizontal]
  rw [h.path.parts_translation,h.oblique]

theorem Data.width_eq (h : Data a b f L R) (hn : Prim n) :
    width n f = max (det n ex) 0 * (a:ℤ) + max (det n ey) 0 * (b:ℤ) + max (det n (hyp a b)) 0 := by
  rw [h.frame.width_eq h.path hn,sum_normals,h.vertical,h.horizontal,h.oblique]
  rw [extent,extent,extent,h.left,h.right,sum_singleton,Nat.cast_one,mul_one]

theorem Data.Wx (h : Data a b f L R) : width ex f = b := by
  rw [h.width_eq prim_ex]
  simp [det,ex,ey,hyp]

theorem Data.Wy (h : Data a b f L R) : width ey f = a := by
  rw [h.width_eq prim_ey]
  simp [det,ex,ey,hyp]

theorem Data.Wd (h : Data a b f L R) (s : Sides a b) : width (hyp a b) f = (a:ℤ)*b := by
  rw [h.width_eq s.hyp,det_self]
  simp [det,ex,ey,hyp,mul_comm]

theorem face_bounds (hf : f ≠ 0) (hw : width n (face m f) = width n f) :
    H n (face m f) = H n f ∧ H (-n) (face m f) = H (-n) f := by
  obtain ⟨u,hu,he⟩ := H_mem n (face_ne m hf)
  obtain ⟨v,hv,he'⟩ := H_mem (-n) (face_ne m hf)
  have hx := H_le n (face_support.mp hu).1
  have hy := H_le (-n) (face_support.mp hv).1
  unfold width at hw
  omega

theorem Data.axes_full (h : Data a b f L R) :
    width ex (face ey f) = width ex f ∧ width ey (face ex f) = width ey f := by
  rw [h.path.face_width prim_ey,h.path.face_width prim_ex,h.vertical,h.horizontal,
    h.left,h.right,h.Wx,h.Wy,show |det ex ey| = 1 by decide,show |det ey ex| = 1 by decide]
  simp

theorem Data.corners (h : Data a b f L R) (hx : H ex f = 0) (hy : H ey f = 0) :
    0 ∈ f.coeff.support ∧ base b ∈ f.coeff.support ∧ tip a ∈ f.coeff.support := by
  obtain ⟨hx₀,hx₁⟩ := face_bounds h.path.ne h.axes_full.1
  have hy₁ := (face_bounds h.path.ne h.axes_full.2).2
  have hwx := h.Wx
  have hwy := h.Wy
  unfold width at hwx hwy
  obtain ⟨u,hu,he⟩ := H_mem ex (face_ne ey h.path.ne)
  obtain ⟨v,hv,he'⟩ := H_mem (-ex) (face_ne ey h.path.ne)
  obtain ⟨w,hw,he''⟩ := H_mem (-ey) (face_ne ex h.path.ne)
  rw [face_support] at hu hv hw
  simp only [ex_height,ey_height,neg_height] at hu hv hw he he' he''
  have h₀ : u = 0 := Prod.ext (by change u.1 = 0; omega) (by change u.2 = 0; omega)
  have h₁ : v = base b := Prod.ext (by change v.1 = b; omega) (by change v.2 = 0; omega)
  have h₂ : w = tip a := Prod.ext (by change w.1 = 0; omega) (by change w.2 = a; omega)
  exact ⟨h₀ ▸ hu.1,h₁ ▸ hv.1,h₂ ▸ hw.1⟩

theorem Data.triangle (h : Data a b f L R) (s : Sides a b) (hx : H ex f = 0)
    (hy : H ey f = 0) : Triangle a b f := by
  obtain ⟨h₀,h₁,h₂⟩ := h.corners hx hy
  have hv (u : V) (hu : u ∈ f.coeff.support) : 0 ≤ u.1 ∧ 0 ≤ u.2 := by
    have hl := H_le ex hu
    have hr := H_le ey hu
    simpa [hx,hy] using And.intro hl hr
  have hh : H (-(hyp a b)) f = 0 := by
    refine le_antisymm (by simpa using H_le (-(hyp a b)) h₀) ?_
    obtain ⟨u,hu,he⟩ := H_mem (-(hyp a b)) h.path.ne
    rw [← he,neg_height,height_hyp,neg_neg]
    exact add_nonneg (mul_nonneg s.apos.le (hv u hu).1) (mul_nonneg s.bpos.le (hv u hu).2)
  refine ⟨h₀,h₁,h₂,?_⟩
  intro u hu
  have hi := H_le (hyp a b) hu
  rw [height_hyp] at hi
  have hd := h.Wd s
  unfold width at hd
  exact ⟨(hv u hu).1,(hv u hu).2,by omega⟩

theorem Data.realized (h : Data a b f L R) (s : Sides a b) : Realized a b L R := by
  let u : V := (-H ex f,-H ey f)
  have ht := h.translate u
  refine ⟨_,ht.triangle s ?_ ?_,ht.path.mutable,ht.vertical,ht.horizontal⟩
  · rw [H_translation _ _ h.path.ne,ex_height]; exact neg_add_cancel _
  rw [H_translation _ _ h.path.ne,ey_height]
  exact neg_add_cancel _

theorem Realized.data (h : Realized a b L R) (s : Sides a b) : ∃ f, Data a b f L R := by
  obtain ⟨f,hf,hm,rfl,rfl⟩ := h
  exact ⟨f,hf.data s (hf.path s hm)⟩

theorem Data.profiles (h : Data a b f L R) (h' : Data a b g L R) (m : V) :
    parts m f = parts m g := by
  by_cases hm : m ∈ normals a b
  · simp only [normals,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact h.vertical.trans h'.vertical.symm
    · exact h.horizontal.trans h'.horizontal.symm
    exact h.oblique.trans h'.oblique.symm
  rw [h.frame _ hm,h'.frame _ hm]

theorem StrictPath.equal (hf : StrictPath f) (hg : StrictPath g)
    (hs : ∀ m, H m f = H m g) (hp : ∀ m, parts m f = parts m g) : f = g := by
  apply hf.unique hg
  refine ⟨hf.ne,hg.ne,fun m _ => (hs m).le,?_⟩
  intro m hm q hq
  lift q to ℕ using hq.le
  rw [(hf.profile hm).eq q (by omega),(hg.profile hm).eq q (by omega),hp,hs]

theorem Triangle.unique (s : Sides a b) (t : Triangle a b f) (t' : Triangle a b g)
    (hf : ZeroMutable f) (hg : ZeroMutable g) (hl : parts ex f = parts ex g)
    (hr : parts ey f = parts ey g) : f = g := by
  have df := t.data s (t.path s hf)
  have dg := t'.data s (t'.path s hg)
  rw [hl,hr] at df
  exact df.path.equal dg.path (fun m => (t.height_eq s m).trans (t'.height_eq s m).symm)
    (df.profiles dg)

theorem Triangle.energy (s : Sides a b) (h : Triangle a b f) (hf : StrictPath f) :
    squares (parts ex f) + squares (parts ey f) = (a:ℤ)*b + 1 := by
  have he := hf.energy (h.frame s hf)
  rw [sum_normals,h.diagonal s hf,h.Hx s,h.Hy s,h.Hd s] at he
  have hz : squares ({1} : Multiset ℕ) = 1 := by simp [squares]
  rw [hz,sum_singleton,Nat.cast_one,mul_one,zero_mul,zero_mul] at he
  omega

end MirrorPeriods.Triangles.ZM

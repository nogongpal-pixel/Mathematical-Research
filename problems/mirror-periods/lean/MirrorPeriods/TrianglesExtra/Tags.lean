module

public import MirrorPeriods.TrianglesExtra.Numbers

/-!
# Finite collections of oriented profiles and their changes of coordinates
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

abbrev Tags := V →₀ Multiset ℕ

def flag (n : V) (L : Multiset ℕ) : Tags := Finsupp.single n L

def dot (n : V) (x : ℕ) := flag n (attachPart x 0)

def spread (n : V) (A : Tags) : ℤ := A.sum (extent n)

def relabel (e : V ≃ V) : Tags ≃+ Tags := Finsupp.domCongr e

def Marks (f : LP) (A : Tags) : Prop := StrictPath f ∧ ∀ n, parts n f = A n

def Orbit (A : Tags) : Prop := ∃ f, Marks f A

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}

theorem flag_apply (n m : V) (L : Multiset ℕ) : flag n L m = if n = m then L else 0 := by
  exact Finsupp.single_apply

@[simp] theorem flag_self (n : V) (L : Multiset ℕ) : flag n L n = L := by
  exact Finsupp.single_eq_same

theorem flag_other (he : n ≠ m) (L : Multiset ℕ) : flag n L m = 0 := by
  rw [flag_apply,ite_eq_right he]

@[simp] theorem flag_zero (n : V) : flag n 0 = 0 := by
  exact Finsupp.single_zero _

theorem flag_add (n : V) (L R : Multiset ℕ) : flag n (L+R) = flag n L + flag n R := by
  exact Finsupp.single_add _ _ _

@[simp] theorem dot_zero (n : V) : dot n 0 = 0 := by
  simp [dot,attachPart]

theorem dot_pos (n : V) (hx : 0 < x) : dot n x = flag n {x} := by
  simp [dot,attachPart,hx.ne']

theorem flag_attach (n : V) (x : ℕ) (L : Multiset ℕ) :
    flag n (attachPart x L) = dot n x + flag n L := by
  by_cases h : x = 0
  · simp [h,attachPart]
  rw [dot_pos n (by omega : 0 < x),← flag_add]
  simp [attachPart,h]

@[simp] theorem relabel_apply (e : V ≃ V) (A : Tags) (m : V) :
    relabel e A (e m) = A m := by
  simp [relabel,Finsupp.equivMapDomain_apply]

@[simp] theorem relabel_flag (e : V ≃ V) (n : V) (L : Multiset ℕ) :
    relabel e (flag n L) = flag (e n) L := by
  apply Finsupp.ext
  intro m
  obtain ⟨m,rfl⟩ := e.surjective m
  rw [relabel_apply,flag_apply,flag_apply]
  simp

@[simp] theorem relabel_dot (e : V ≃ V) (n : V) (x : ℕ) : relabel e (dot n x) = dot (e n) x := by
  rw [dot,relabel_flag,dot]

@[simp] theorem spread_zero (n : V) : spread n 0 = 0 := by
  simp [spread]

@[simp] theorem spread_add (n : V) (A B : Tags) :
    spread n (A+B) = spread n A + spread n B := by
  apply Finsupp.sum_add_index'
  · simp [extent]
  intro m L R
  rw [extent,extent,extent,sum_add,Nat.cast_add,mul_add]

@[simp] theorem spread_flag (n m : V) (L : Multiset ℕ) :
    spread n (flag m L) = max (det n m) 0 * (L.sum:ℤ) := by
  apply Finsupp.sum_single_index (h := extent n)
  simp [extent]

@[simp] theorem spread_dot (n m : V) (x : ℕ) : spread n (dot m x) = max (det n m) 0 * (x:ℤ) := by
  rw [dot,spread_flag,sum_attach,sum_zero,add_zero]

theorem Marks.width_eq (h : Marks f A) (hn : Prim n) : width n f = spread n A := by
  have hs : Frame f A.support := fun m hm => by rw [h.2,Finsupp.notMem_support_iff.mp hm]
  rw [hs.width_eq h.1 hn]
  simp_rw [h.2]
  rfl

@[simp] theorem fan_apply (n m : V) (p : ℤ) : fan n p m = bend n p m := by
  rfl

@[simp] theorem spread_fan (n : V) (p : ℤ) (A : Tags) :
    spread n (relabel (fan n p) A) = spread n A := by
  induction A using Finsupp.induction_linear
  · simp
  · simp [*]
  case single m L =>
    change spread n (relabel _ (flag m L)) = spread n (flag m L)
    rw [relabel_flag,spread_flag,fan_apply,det_flip,bend_det,← det_flip,spread_flag]

theorem Marks.change (h : Marks f A) (e : V ≃+ V) :
    Marks (change e f) (relabel (normalEquiv e) A) := by
  refine ⟨h.1.linear e,?_⟩
  intro m
  obtain ⟨m,rfl⟩ := (normalEquiv e).surjective m
  rw [relabel_apply]
  exact (h.1.parts_change m e).trans (h.2 m)

theorem Orbit.change (h : Orbit A) (e : V ≃+ V) : Orbit (relabel (normalEquiv e) A) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨_,hf.change e⟩

theorem Orbit.segment (hn : Prim n) : Orbit (dot n 1 + dot (-n) 1) := by
  refine ⟨bin n,.start hn,?_⟩
  intro m
  rw [parts_bin hn,Finsupp.add_apply,dot_pos _ one_pos,dot_pos _ one_pos]
  by_cases h : n = m
  · subst m; simp [flag_apply,hn.ne_neg,Ne.symm hn.ne_neg]
  rw [flag_other h,zero_add,flag_apply]
  simp [Ne.symm h,eq_comm]

def triangleTags (a b : ℕ) (L R : Multiset ℕ) :=
  flag ex L + flag ey R + dot (hyp a b) 1

theorem marks_triangle (hf : StrictPath f) (hl : L.sum = a) (hr : R.sum = b) :
    Marks f (triangleTags a b L R) ↔ Data a b f L R := by
  have hx : triangleTags a b L R ex = L := by
    simp [triangleTags,dot_pos _ one_pos,flag_apply,Ne.symm axis_ne,Ne.symm (hyp_ne_x a b)]
  have hy : triangleTags a b L R ey = R := by
    simp [triangleTags,dot_pos _ one_pos,flag_apply,axis_ne,Ne.symm (hyp_ne_y a b)]
  have hd : triangleTags a b L R (hyp a b) = {1} := by
    simp [triangleTags,dot_pos _ one_pos,flag_apply,hyp_ne_x,hyp_ne_y]
  have ho (m : V) (hm : m ∉ normals a b) : triangleTags a b L R m = 0 := by
    simp only [normals,Finset.mem_insert,Finset.mem_singleton,not_or] at hm
    simp [triangleTags,dot_pos _ one_pos,flag_apply,Ne.symm hm.1,Ne.symm hm.2.1,Ne.symm hm.2.2]
  constructor
  · intro h
    exact ⟨hf,fun m hm => (h.2 m).trans (ho _ hm),(h.2 _).trans hx,(h.2 _).trans hy,(h.2 _).trans hd,hl,hr⟩
  intro h
  refine ⟨hf,?_⟩
  intro m
  by_cases hm : m ∈ normals a b
  · simp only [normals,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact h.vertical.trans hx.symm
    · exact h.horizontal.trans hy.symm
    exact h.oblique.trans hd.symm
  rw [h.frame _ hm,ho _ hm]

theorem orbit_triangle (s : Sides a b) (hl : L.sum = a) (hr : R.sum = b) :
    Orbit (triangleTags a b L R) ↔ Realized a b L R := by
  constructor
  · rintro ⟨f,h⟩; exact ((marks_triangle h.1 hl hr).mp h).realized s
  intro h
  obtain ⟨_,hd⟩ := h.data s
  exact ⟨_,(marks_triangle hd.path hl hr).mpr hd⟩

end MirrorPeriods.Triangles.ZM

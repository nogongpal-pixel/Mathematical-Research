module

public import MirrorPeriods.TrianglesExtra.Recovery

/-!
# The joint bound and the injection from actual polynomials to numerical candidates
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def asPartition (L : Multiset ℕ) {a : ℕ} (hp : Positive L) (he : L.sum = a) :
    Nat.Partition a := ⟨L,fun {_} hi => hp _ hi,he⟩

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}

theorem StrictPath.independent (hf : StrictPath f) (hn : Prim n) (hw : 0 < width n f) :
    ¬bin n ∣ f := by
  intro hd
  have he := (hf.strip_of_dvd hn hd).width_eq n
  rw [det_self,abs_zero,mul_zero] at he
  omega

theorem StrictPath.largest_le (hf : StrictPath f) (hn : Prim n) (hw : 0 < width n f) :
    (largest (parts n f):ℤ) ≤ width n f := by
  have he := hf.side_bound hn (hf.independent hn hw)
  omega

theorem Move.sector (h : Move n c 1 f g) (hf : f ≠ 0)
    (hd : det m n = 1 ∨ det m n = -1) :
    width (bend n 1 m) g = c - H m f - H (-(m+n)) f := by
  have he : bend n 1 (-(m+n)) = -(bend n 1 m) := by
    rw [bend_formula,bend_formula,det_neg,det_add,det_self,det_flip n m]
    rcases hd with h₁|h₁ <;> simp [h₁]
  have h₁ : det (-(m+n)) n = -det m n := by simp
  rw [width,← he,h.fan_height hf (by rw [h₁]; omega),h.fan_height hf (by omega),h₁]
  rcases hd with x|x <;> rw [x] <;> norm_num <;> ring

theorem StrictPath.joint (hf : StrictPath f) (hn : Prim n)
    (hm : Prim m) (hd : det m n = 1 ∨ det m n = -1)
    (hw : 0 < width n f) (ha : (largest (parts n f):ℤ) < -H n f - H m f - H (-(m+n)) f) :
    (largest (parts n f):ℤ) + largest (parts m f) ≤ -H n f - H m f - H (-(m+n)) f := by
  obtain ⟨c,g,h,ht⟩ := strict_exists hn hf.ne 1
  have hg := hf.step hn h (hf.independent hn hw) ht
  have hc := h.strict_constant hf hn ht
  have he := h.sector hf.ne hd
  have hh := hg.largest_le (hm.bend n 1) (by omega)
  rw [((hf.profile hm).transfer hm hf.ne (by omega) h).parts_eq (hm.bend n 1)] at hh
  omega

theorem Triangle.slant (h : Triangle a b f) (s : Sides a b) :
    H (-(ex+ey)) f = -((max a b:ℕ) : ℤ) := by
  rw [h.height_eq s,neg_height,neg_height,add_height,add_height,ex_height,ex_height,ey_height,ey_height]
  simp only [base,tip]
  omega

theorem Triangle.joint (h : Triangle a b f) (s : Sides a b) (hd : a ≠ b)
    (hf : StrictPath f) : largest (parts ex f) + largest (parts ey f) ≤ max a b := by
  have hx := h.Hx s
  have hy := h.Hy s
  have hh := h.slant s
  rcases lt_or_gt_of_ne hd with ha|ha
  · have hb := largest_le_sum (parts ex f)
    rw [h.vert_size s hf] at hb
    rw [add_comm ex ey] at hh
    have he := hf.joint prim_ex prim_ey (by decide) (by rw [h.Wx s]; exact s.bpos) (by omega)
    omega
  have hb := largest_le_sum (parts ey f)
  rw [h.hor_size s hf] at hb
  have he := hf.joint prim_ey prim_ex (by decide) (by rw [h.Wy s]; exact s.apos) (by omega)
  omega

theorem Realized.admissible (s : Sides a b) (hd : a ≠ b) {p : a.Partition} {q : b.Partition}
    (h : Realized a b p.parts q.parts) : Admissible p q := by
  obtain ⟨f,t,hm,hx,hy⟩ := h
  have hf := t.path s hm
  constructor
  · rw [← hx,← hy]; exact t.energy s hf
  · have he := hf.largest_le prim_ex (by rw [t.Wx s]; exact s.bpos)
    rw [t.Wx s,hx] at he
    omega
  · have he := hf.largest_le prim_ey (by rw [t.Wy s]; exact s.apos)
    rw [t.Wy s,hy] at he
    omega
  rw [← hx,← hy]
  exact t.joint s hd hf

abbrev Polys (a b : ℕ) := {f : LP // Triangle a b f ∧ ZeroMutable f}

abbrev SingletonPolys (a b : ℕ) := {f : Polys a b // parts ex f.val = {a}}

def Occurs (z : Pairs a b) : Prop := Realized a b z.val.1.parts z.val.2.parts

abbrev Actual (a b : ℕ) := {z : Pairs a b // Occurs z}
abbrev ActualFull (a b : ℕ) := {z : Full a b // Occurs z.val}

theorem Polys.path (s : Sides a b) (f : Polys a b) : StrictPath f.val :=
  f.property.1.path s f.property.2

def Polys.vert (s : Sides a b) (f : Polys a b) : a.Partition :=
  asPartition (parts ex f.val) (parts_pos _ _) (f.property.1.vert_size s (f.path s))

def Polys.hor (s : Sides a b) (f : Polys a b) : b.Partition :=
  asPartition (parts ey f.val) (parts_pos _ _) (f.property.1.hor_size s (f.path s))

theorem Polys.realized (s : Sides a b) (f : Polys a b) :
    Realized a b (f.vert s).parts (f.hor s).parts := by
  exact ⟨f.val,f.property.1,f.property.2,rfl,rfl⟩

def Polys.candidate (s : Sides a b) (hd : a ≠ b) (f : Polys a b) : Actual a b :=
  ⟨⟨(f.vert s,f.hor s), (f.realized s).admissible s hd⟩,f.realized s⟩

theorem Polys.bijective (s : Sides a b) (hd : a ≠ b) :
    Function.Bijective (Polys.candidate s hd) := by
  constructor
  · intro f g he
    have hx := congrArg (fun z => z.val.val.1.parts) he
    have hy := congrArg (fun z => z.val.val.2.parts) he
    exact Subtype.ext (Triangle.unique s f.property.1 g.property.1 f.property.2 g.property.2 hx hy)
  intro z
  obtain ⟨f,t,hm,hx,hy⟩ := z.property
  refine ⟨⟨f,t,hm⟩,?_⟩
  exact Subtype.ext (Subtype.ext (Prod.ext (Nat.Partition.ext hx) (Nat.Partition.ext hy)))

def candidates (s : Sides a b) (hd : a ≠ b) : Polys a b ≃ Actual a b :=
  Equiv.ofBijective _ (Polys.bijective s hd)

def fullCandidates (s : Sides a b) (hd : a ≠ b) : SingletonPolys a b ≃ ActualFull a b :=
  (Equiv.subtypeEquiv (candidates s hd)
    (p := fun f => parts ex f.val = {a}) (q := fun z => z.val.val.1.parts = {a})
    (fun _ => Iff.rfl)).trans
    ⟨fun z => ⟨⟨z.val.val,z.property⟩,z.val.property⟩,
     fun z => ⟨⟨z.val.val,z.property⟩,z.val.property⟩,
     fun _ => rfl,fun _ => rfl⟩

end MirrorPeriods.Triangles.ZM

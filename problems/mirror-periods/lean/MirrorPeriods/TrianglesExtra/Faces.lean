module

public import MirrorPeriods.TrianglesExtra.Indecomposable

/-!
# Exposed faces and the three partitions of a primitive triangle
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def normals (a b : ℕ) : Finset V := {ex,ey,hyp a b}

structure Data (a b : ℕ) (f : LP) (L R : Multiset ℕ) : Prop where
  path : StrictPath f
  frame : Frame f (normals a b)
  vertical : parts ex f = L
  horizontal : parts ey f = R
  oblique : parts (hyp a b) f = {1}
  left : L.sum = a
  right : R.sum = b

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {S T : Finset V}

theorem axis_ne : ex ≠ ey := by
  decide

theorem hyp_ne_x (a b : ℕ) : ex ≠ hyp a b := by
  intro h
  have he := congrArg Prod.fst h
  simp [ex,hyp] at he
  omega

theorem hyp_ne_y (a b : ℕ) : ey ≠ hyp a b := by
  intro h
  have he := congrArg Prod.snd h
  simp [ey,hyp] at he
  omega

theorem sum_normals (a b : ℕ) (F : V → ℤ) :
    ∑ m ∈ normals a b, F m = F ex + F ey + F (hyp a b) := by
  rw [normals,sum_insert (by simp [axis_ne,hyp_ne_x]),sum_pair (hyp_ne_y _ _),add_assoc]

theorem width_face (hf : f ≠ 0) (n m : V) : width n (face m f) ≤ width n f := by
  obtain ⟨u,hu,he⟩ := H_mem n (face_ne m hf)
  obtain ⟨v,hv,he'⟩ := H_mem (-n) (face_ne m hf)
  have hx := H_le n (face_support.mp hu).1
  have hy := H_le (-n) (face_support.mp hv).1
  unfold width
  omega

theorem width_full (hf : f ≠ 0) (hu : u ∈ (face m f).coeff.support)
    (hv : v ∈ (face m f).coeff.support) (he : height n v - height n u = width n f) :
    width n (face m f) = width n f := by
  refine le_antisymm (width_face hf n m) ?_
  have hx := H_le n hu
  have hy := le_top n hv
  unfold width at *
  omega

theorem Triangle.vert_size (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f) :
    (parts ex f).sum = a := by
  have hu := (face_support (n := ex) (f := f) (u := (0:V))).mpr ⟨h.zero, by rw [h.Hx s,height_zero]⟩
  have hv := (face_support (n := ex) (u := tip a)).mpr ⟨h.ver,by rw [h.Hx s,ex_height]; rfl⟩
  have he := width_full h.ne hu hv (n := ey) (by rw [h.Wy s,ey_height,height_zero,sub_zero]; rfl)
  rw [hf.face_width prim_ex,h.Wy s] at he
  rw [show |det ey ex| = 1 by decide,mul_one] at he
  omega

theorem Triangle.hor_size (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f) :
    (parts ey f).sum = b := by
  have hu := (face_support (n := ey) (f := f) (u := (0:V))).mpr ⟨h.zero, by rw [h.Hy s,height_zero]⟩
  have hv := (face_support (n := ey) (u := base b)).mpr ⟨h.hor,by rw [h.Hy s,ey_height]; rfl⟩
  have he := width_full h.ne hu hv (n := ex) (by rw [h.Wx s,ex_height,height_zero,sub_zero]; rfl)
  rw [hf.face_width prim_ey,h.Wx s] at he
  rw [show |det ex ey| = 1 by decide,mul_one] at he
  omega

theorem singleton_of_sum (hl : Positive L) (he : L.sum = 1) : L = {1} := by
  have h₀ := hl _ (largest_mem (show 0 < L.sum by omega))
  have h₁ := largest_le_sum L
  have h₂ := sum_rest hl
  have h : rest L = 0 := by_contra fun hn => by have := (rest_pos hl).sum_pos hn; omega
  rw [← attach_rest hl,h,show largest L = 1 by omega]
  simp [attachPart]

theorem Triangle.diagonal (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f) :
    parts (hyp a b) f = {1} := by
  have hu := (face_support (n := hyp a b) (u := tip a)).mpr
    ⟨h.ver, by rw [h.Hd s,height_hyp]; simp [tip,mul_comm]⟩
  have hv := (face_support (n := hyp a b) (u := base b)).mpr
    ⟨h.hor,by rw [h.Hd s,height_hyp]; simp [base]⟩
  have he := width_full h.ne hu hv (n := ex) (by rw [h.Wx s,ex_height,ex_height]; simp [base,tip])
  rw [hf.face_width s.hyp,h.Wx s,show |det ex (hyp a b)| = (b:ℤ) by simp [ex,det,hyp]] at he
  apply singleton_of_sum (parts_pos _ _)
  have he' := mul_right_cancel₀ s.bpos.ne' (he.trans (one_mul (b:ℤ)).symm)
  omega

theorem StrictPath.exhausted (hf : StrictPath f) (hn : Prim n) (hu : u ≠ m)
    (hs : width n f = extent n m (parts m f)) (hd : 0 < det n u) : parts u f = 0 := by
  obtain ⟨S,hS⟩ := hf.frame
  have ht : Frame f (insert u (insert m S)) := hS.extend (by intro x hx; simp [hx])
  rw [ht.width_eq hf hn] at hs
  have hk : ({u,m} : Finset V) ⊆ insert u (insert m S) := by
    intro x hx
    simp only [mem_insert,mem_singleton] at *
    tauto
  have hl : ∑ x ∈ ({u,m} : Finset V), extent n x (parts x f) ≤ extent n m (parts m f) := by
    apply le_trans _ hs.le
    exact sum_le_sum_of_subset_of_nonneg hk fun x _ _ => mul_nonneg (le_max_right _ _) (Int.natCast_nonneg _)
  rw [sum_pair hu] at hl
  by_contra he
  have hp : 0 < extent n u (parts u f) := mul_pos (hd.trans_le (le_max_left _ _))
    (by exact_mod_cast (parts_pos _ _).sum_pos he)
  omega

theorem Triangle.frame (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f) :
    Frame f (normals a b) := by
  intro m hm
  simp only [normals,mem_insert,mem_singleton,not_or] at hm
  rcases lt_trichotomy 0 m.2 with h₁|h₁|h₁
  · apply hf.exhausted prim_ex hm.2.1
    · rw [h.Wx s,extent,h.hor_size s hf,show max (det ex ey) 0 = 1 by decide,one_mul]
    simpa [det,ex] using h₁
  · rcases lt_trichotomy 0 m.1 with h₂|h₂|h₂
    · apply hf.exhausted prim_ey.neg hm.1
      · rw [width_neg,h.Wy s,extent,h.vert_size s hf,show max (det (-ey) ex) 0 = 1 by decide,one_mul]
      simpa [det,ey] using h₂
    · have he : m = 0 := Prod.ext h₂.symm h₁.symm
      exact parts_eq_zero (fun h => h.ne he) f
    apply hf.exhausted prim_ey hm.2.2
    · rw [h.Wy s,extent,h.diagonal s hf]; simp [det,ey,hyp]
    simpa [det,ey] using h₂
  apply hf.exhausted prim_ex.neg hm.2.2
  · rw [width_neg,h.Wx s,extent,h.diagonal s hf]; simp [det,ex,hyp]
  simpa [det,ex] using h₁

theorem Triangle.data (h : Triangle a b f) (s : Sides a b) (hf : StrictPath f) :
    Data a b f (parts ex f) (parts ey f) := by
  exact ⟨hf,h.frame s hf,rfl,rfl,h.diagonal s hf,h.vert_size s hf,h.hor_size s hf⟩

end MirrorPeriods.Triangles.ZM

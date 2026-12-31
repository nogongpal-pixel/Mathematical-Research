module

public import MirrorPeriods.TrianglesExtra.Frame

/-!
# Finite support and exact updates under change of coordinates and mutation
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

variable {S T : Finset V}

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Prim.ne_neg (hn : Prim n) : n ≠ -n := by
  intro he
  obtain ⟨m,hm⟩ := hn
  have h := congrArg (height · m) he
  rw [neg_height] at h
  omega

theorem poly_bin (hn : Prim n) : poly (bin n) = {0,tan n} := by
  ext u
  rw [mem_poly,mem_insert,mem_singleton]
  constructor
  · intro hu
    have hh := hu.bounds hn
    simp only [H_bin,neg_det,det_self] at hh
    obtain ⟨r,rfl⟩ := hn.horizontal (show height n u = 0 by omega)
    obtain ⟨m,hm,hd⟩ := tangent_normal hn
    have he := hu.bounds hm
    rw [height_smul,height_tan,H_bin,H_bin,neg_det,hd,mul_one] at he
    rcases show r = 0 ∨ r = 1 by omega with rfl|rfl <;> simp
  rintro (rfl|rfl) m _
  · rw [height_zero,H_bin]; exact min_le_left _ _
  rw [height_tan,H_bin]
  exact min_le_right _ _

theorem card_bin (hn : Prim n) : (poly (bin n)).card = 2 := by
  rw [poly_bin hn,card_pair (Ne.symm hn.tangent.ne)]

theorem parts_bin (hn : Prim n) (m : V) :
    parts m (bin n) = if m = n ∨ m = -n then {1} else 0 := by
  by_cases hm : Prim m
  · have he : det m n = 0 ↔ m = n ∨ m = -n := by
      refine ⟨hn.eq_or_neg hm,?_⟩
      rintro (rfl|rfl) <;> simp
    simp only [(profile_bin hn hm).parts_eq hm,he]
  have he : ¬(m = n ∨ m = -n) := by rintro (rfl|rfl); exact hm hn; exact hm hn.neg
  rw [parts_eq_zero hm,ite_eq_right he]

theorem frame_bin (hn : Prim n) : Frame (bin n) {n,-n} := by
  intro m hm
  rw [parts_bin hn,ite_eq_right (by simpa using hm)]

theorem StrictPath.parts_translation (hf : StrictPath f) (n u : V) :
    parts n (mon u*f) = parts n f := by
  by_cases hn : Prim n
  · exact ((hf.profile hn).translate hn hf.ne u).parts_eq hn
  rw [parts_eq_zero hn,parts_eq_zero hn]

theorem StrictPath.parts_change (hf : StrictPath f) (n : V) (e : V ≃+ V) :
    parts (liftNormal e n) (change e f) = parts n f := by
  by_cases hn : Prim n
  · exact ((hf.profile hn).basis hn hf.ne e).parts_eq (hn.lift e)
  have hn' : ¬Prim (liftNormal e n) := fun h => hn (by simpa using h.lift e.symm)
  rw [parts_eq_zero hn',parts_eq_zero hn]

theorem Frame.translate (h : Frame f S) (hf : StrictPath f) (u : V) : Frame (mon u*f) S := by
  intro n hn
  rw [hf.parts_translation,h n hn]

theorem Frame.change (h : Frame f S) (hf : StrictPath f) (e : V ≃+ V) :
    Frame (change e f) (S.map (normalEquiv e).toEmbedding) := by
  intro n hn
  rw [mem_map_equiv] at hn
  simpa using (hf.parts_change (liftNormal e.symm n) e).trans (h _ hn)

@[simp] theorem bend_fixed (n : V) (p : ℤ) : bend n p n = n := by
  simp [bend]

@[simp] theorem bend_opposite (n : V) (p : ℤ) : bend n p (-n) = -n := by
  simp [bend]

theorem Move.parts_other (h : Move n c p f g) (hf : StrictPath f) (hn : Prim n)
    (hl : m ≠ n) (hr : m ≠ -n) : parts (bend n p m) g = parts m f := by
  by_cases hm : Prim m
  · have hd : det m n ≠ 0 := fun he => (hn.eq_or_neg hm he).elim hl hr
    exact ((hf.profile hm).transfer hm hf.ne hd h).parts_eq (hm.bend n p)
  have hm' : ¬Prim (bend n p m) := fun h => hm (by simpa [bend_inverse] using h.bend n (-p))
  rw [parts_eq_zero hm',parts_eq_zero hm]

theorem Frame.move (hs : Frame f S) (h : Move n c p f g) (hf : StrictPath f) (hn : Prim n)
    (hl : n ∈ S) (hr : -n ∈ S) : Frame g (S.map (fan n p).toEmbedding) := by
  intro m hm
  rw [mem_map_equiv] at hm
  have he := h.parts_other hf hn (m := (fan n p).symm m)
    (fun e => hm (e.symm ▸ hl)) (fun e => hm (e.symm ▸ hr))
  rw [show bend n p ((fan n p).symm m) = m from (fan n p).apply_symm_apply m] at he
  exact he.trans (hs _ hm)

theorem Move.parts_left (h : Move n c 1 f g) (hf : StrictPath f) (hn : Prim n)
    (ht : ¬bin n ∣ g) : parts n g = rest (parts n f) := by
  exact ((hf.profile hn).remove hn hf.ne h ht).parts_eq hn

theorem Move.parts_right (h : Move n c 1 f g) (hf : StrictPath f) (hn : Prim n)
    (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) : parts (-n) g =
      attachPart (complement n f (parts n f)) (parts (-n) f) := by
  exact ((hf.profile hn).insert (hf.profile hn.neg) hn hf.ne h hs ht).parts_eq hn.neg

theorem StrictPath.side_bound (hf : StrictPath f) (hn : Prim n) (hs : ¬bin n ∣ f) :
    (largest (parts n f):ℤ) + largest (parts (-n) f) ≤ width n f := by
  exact (hf.profile hn).bounds (hf.profile hn.neg) hn hf.ne hs

theorem StrictPath.complement_eq (hf : StrictPath f) (hn : Prim n) (hs : ¬bin n ∣ f) :
    (complement n f (parts n f):ℤ) = width n f - largest (parts n f) := by
  have h := hf.side_bound hn hs
  unfold complement
  omega

theorem Move.strict_constant (h : Move n c 1 f g) (hf : StrictPath f) (hn : Prim n)
    (ht : ¬bin n ∣ g) : c = -H n f - largest (parts n f) := by
  rw [h.constant hn hf.ne ht,(hf.profile hn).first]
  omega

theorem StrictPath.frame (hf : StrictPath f) : ∃ S, Frame f S := by
  induction hf
  case start hn => exact ⟨_,frame_bin hn⟩
  case translate hf u ih => exact ⟨_,ih.choose_spec.translate hf u⟩
  case linear hf e ih => exact ⟨_,ih.choose_spec.change hf e⟩
  case step n _ _ _ hf hn h _ _ ih =>
    obtain ⟨S,hS⟩ := ih
    have hT : Frame _ (insert n (insert (-n) S)) := hS.extend (by intro x hx; simp [hx])
    exact ⟨_,hT.move h hf hn (by simp) (by simp)⟩

end MirrorPeriods.Triangles.ZM

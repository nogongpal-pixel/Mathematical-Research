module

public import MirrorPeriods.TrianglesExtra.Persistence

/-!
# Normalized edge polynomials and their true lattice lengths
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- A normalized binomial row. Translation is unrestricted. -/
def Strip (n : V) (k : ℕ) (f : LP) : Prop :=
  ∃ u, f = mon u * bin n ^ k

def Edge (n : V) (k : ℕ) (f : LP) := Strip n k (face n f)

def Regular (f : LP) := ∀ n, Prim n → ∃ k, Edge n k f

variable {k l : ℕ}

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Strip.of_mon (n u : V) : Strip n 0 (mon u) := by
  exact ⟨u, by simp⟩

theorem Strip.of_bin (n : V) : Strip n 1 (bin n) := by
  exact ⟨0,by simp⟩

theorem Strip.ne (h : Strip n k f) : f ≠ 0 := by
  obtain ⟨u,rfl⟩ := h
  exact mul_ne_zero (mon_ne _) (pow_ne_zero k (bin_ne _))

theorem Strip.order (h : Strip n k f) (hn : Prim n) : ord n f = k := by
  obtain ⟨u,rfl⟩ := h
  rw [ord_unit_mul hn (mon_unit _) (pow_ne_zero _ (bin_ne _)),ord_pow_bin hn]

theorem Strip.translate (h : Strip n k f) (v : V) : Strip n k (mon v * f) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨v+u, by rw [← mul_assoc,mon_mul]⟩

theorem Strip.flip (h : Strip n k f) : Strip (-n) k f := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u+(k:ℤ) • tan n,?_⟩
  rw [bin_neg,mul_pow,mon_pow,← mul_assoc,mon_mul,smul_neg,add_neg_cancel_right]

theorem Strip.basis (h : Strip n k f) (hn : Prim n) (e : V ≃+ V) :
    Strip (liftNormal e n) k (change e f) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,hv⟩ := change_bin hn e
  refine ⟨e u + (k:ℤ) • v, ?_⟩
  rw [map_mul,change_mon,map_pow,hv,mul_pow,mon_pow,← mul_assoc,mon_mul]

theorem Strip.scaled (h : Strip n k f) (s : Scale n c f g) (hn : Prim n) :
    ∃ l, Strip n l g ∧ (l:ℤ) = k + c := by
  have hh := s.shift hn h.ne
  rw [h.order hn] at hh
  let l := ((k:ℤ)+c).toNat
  have he : (l:ℤ) = k+c := Int.toNat_of_nonneg (by rw [← hh]; exact ord_nonneg n g)
  refine ⟨l,?_,he⟩
  obtain ⟨u,rfl⟩ := h
  refine ⟨u,s.unique ?_⟩
  refine ⟨l,k,by omega,?_⟩
  rw [mul_left_comm, mul_left_comm (bin n ^ k),mul_comm (bin n ^ l)]

theorem Edge.order (h : Edge n k f) (hn : Prim n) : ord n (face n f) = k := by
  exact Strip.order h hn

theorem Edge.unique (h : Edge n k f) (hn : Prim n) (g : Edge n l f) : k = l := by
  have e := (h.order hn).symm.trans (g.order hn)
  omega

theorem Edge.translate (h : Edge n k f) (hf : f ≠ 0) (v : V) : Edge n k (mon v * f) := by
  rw [Edge,face_translation _ _ hf]
  exact Strip.translate h _

theorem Edge.basis (h : Edge n k f) (hn : Prim n) (e : V ≃+ V) :
    Edge (liftNormal e n) k (change e f) := by
  rw [Edge,change_face]
  exact Strip.basis h hn e

theorem Edge.transverse (h : Edge m k f) (hm : Prim m) (hd : det m n ≠ 0)
    (hf : f ≠ 0) (mv : Move n c p f g) : Edge (bend n p m) k g := by
  rw [bend]
  split
  · rename_i hx
    have hp : 0 < det (liftNormal (shear n p) m) (-n) := by rw [det_neg,shear_det]; omega
    rw [Edge,← mv.reverse_tangent.face_transverse hp]
    exact (h.basis hm _).translate ((map_ne_zero_iff _ (change _).injective).mpr hf) _
  rw [Edge,← mv.face_transverse (show 0 < det m n by omega)]
  exact h

theorem Move.top_scale (h : Move n c p f g) :
    Scale n (c+p*(-H (-n) f)) (face (-n) f) (face (-n) g) := by
  rw [face,face,← h.top_eq,cut_neg,cut_neg]
  exact h _

theorem Regular.move (r : Regular f) (hn : Prim n) (hf : f ≠ 0) (h : Move n c p f g) : Regular g := by
  intro m hm
  by_cases hd : det m n = 0
  · rcases hn.eq_or_neg hm hd with rfl|rfl
    · obtain ⟨k,hk⟩ := r _ hm
      obtain ⟨l,hl,_⟩ := Strip.scaled hk h.face_scale hm
      exact ⟨l,hl⟩
    obtain ⟨k,hk⟩ := r _ hm
    have hh := Strip.flip hk
    rw [neg_neg] at hh
    obtain ⟨l,hl,_⟩ := hh.scaled h.top_scale hn
    exact ⟨l,hl.flip⟩
  obtain ⟨k,hk⟩ := r _ (hm.bend n (-p))
  have h₁ := hk.transverse (hm.bend n (-p)) (n := n) (by rwa [bend_det]) hf h
  rw [show bend n p (bend n (-p) m) = m from (fan n p).apply_symm_apply m] at h₁
  exact ⟨k,h₁⟩

theorem face_bin_neg (h : det m n < 0) : face m (bin n) = mon (tan n) := by
  have h₁ : 0 < det m (-n) := by rw [det_neg]; omega
  have hh := face_bin_pos h₁
  rw [bin_neg,face_translation _ _ (bin_ne _)] at hh
  have he := congrArg (mon (tan n) * ·) hh
  simpa [← mul_assoc] using he

theorem regular_bin (hn : Prim n) : Regular (bin n) := by
  intro m hm
  have hx := (level_bin n).face_eq
  rcases lt_trichotomy (det m n) 0 with h|h|h
  · exact ⟨0,by rw [Edge,face_bin_neg h]; exact Strip.of_mon _ _⟩
  · rcases hn.eq_or_neg hm h with rfl|rfl
    · exact ⟨1,by rw [Edge,hx]; exact Strip.of_bin _⟩
    have hl : Level (-n) 0 (bin n) := by simpa [level_iff,cut_neg] using (level_bin n).cut_eq
    exact ⟨1,by rw [Edge,hl.face_eq]; exact (Strip.of_bin n).flip⟩
  exact ⟨0,by rw [Edge,face_bin_pos h]; exact ⟨0,by simp⟩⟩

theorem StrictPath.regular (h : StrictPath f) : Regular f := by
  induction h
  case start hn => exact regular_bin hn
  case translate hf u ih =>
    intro m hm
    obtain ⟨k,hk⟩ := ih m hm
    exact ⟨k,hk.translate hf.ne u⟩
  case linear hf e ih =>
    intro m hm
    obtain ⟨k,hk⟩ := ih _ (hm.lift e.symm)
    exact ⟨k,by simpa using hk.basis (hm.lift e.symm) e⟩
  case step hf hn h _ _ ih => exact ih.move hn hf.ne h

theorem level_of_width (h : width m f = 0) : Level m (H m f) f := by
  intro u hu
  have hi := H_le m hu
  have hj := le_top m hu
  rw [width] at h
  omega

theorem width_unit (n : V) (hf : IsUnit f) : width n f = 0 := by
  have h := width_dvd n (one_ne_zero (α := LP)) hf.dvd
  rw [(level_one n).width_eq] at h
  exact le_antisymm h (width_nonneg n _)

theorem StrictPath.strip_of_dvd (h : StrictPath f) (hn : Prim n) (hd : bin n ∣ f) :
    Strip n 1 f := by
  obtain ⟨u,hu⟩ := hd
  have hi := (h.prime.irreducible.isUnit_or_isUnit hu).resolve_left (not_unit hn)
  have hw : width n f = 0 := by
    rw [hu,width_mul _ (bin_ne _) hi.ne_zero,width_unit _ hi,(level_bin n).width_eq,add_zero]
  obtain ⟨k,hk⟩ := h.regular n hn
  rw [Edge,(level_of_width hw).face_eq] at hk
  have ho := hk.order hn
  rw [hu,ord_mul hn (bin_ne _) hi.ne_zero,ord_unit n hi,ord_bin hn] at ho
  rwa [show k = 1 by omega] at hk

end MirrorPeriods.Triangles.ZM

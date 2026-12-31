module

public import MirrorPeriods.TrianglesExtra.Dominance
public import MirrorPeriods.TrianglesExtra.Prefixes

/-!
# Partitions recovered from intrinsic divisibility orders
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

structure Profile (n : V) (f : LP) (L : Multiset ℕ) : Prop where
  pos : Positive L
  eq : ∀ k : ℕ, 0 < k → G n k f = k * H n f + topSum L k

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}
variable {L R : Multiset ℕ} {k l x y : ℕ}

theorem Profile.unique (hl : Profile n f L) (hr : Profile n f R) : L = R := by
  apply topSum_inj hl.pos hr.pos
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have hx := (hl.eq k (by omega)).symm.trans (hr.eq k (by omega))
  exact add_left_cancel hx

theorem Profile.first (hl : Profile n f L) : G n 1 f = H n f + largest L := by
  simpa using hl.eq 1 one_pos

theorem Profile.all (hl : Profile n f L) (hn : Prim n) (hf : f ≠ 0) (hnf : ¬bin n ∣ f)
    (k : ℕ) : G n k f = k * H n f + topSum L k := by
  rcases Nat.eq_zero_or_pos k with h|h
  · simp [h,G_zero hn hf,(ord_zero hn hf).mpr hnf]
  exact hl.eq k h

theorem Profile.size (hl : Profile n f L) (hf : f ≠ 0) : ord n (face n f) = L.sum := by
  let k := L.card + (ord n (face n f)).toNat + 1
  have he := hl.eq k (by unfold k; omega)
  rw [G_tail n hf (by unfold k; omega),topSum_all hl.pos (by unfold k; omega)] at he
  omega

theorem Profile.bounds (hl : Profile n f L) (hr : Profile (-n) f R)
    (hn : Prim n) (hf : f ≠ 0) (hnf : ¬bin n ∣ f) :
    (largest L:ℤ) + largest R ≤ width n f := by
  have h := G_concave n hf 0
  rw [zero_sub, zero_add, G_zero hn hf,(ord_zero hn hf).mpr hnf,← G_opposite hn hf,hl.first,hr.first] at h
  unfold width
  omega

theorem Profile.translate (hl : Profile n f L) (hn : Prim n) (hf : f ≠ 0) (u : V) :
    Profile n (mon u * f) L := by
  refine ⟨hl.pos, ?_⟩
  intro k hk
  rw [G_translation hn hf,hl.eq k hk,H_translation _ _ hf]
  ring

theorem Profile.basis (hl : Profile n f L) (hn : Prim n) (hf : f ≠ 0) (e : V ≃+ V) :
    Profile (liftNormal e n) (change e f) L := by
  refine ⟨hl.pos, ?_⟩
  intro k hk
  rw [G_change hn hf,hl.eq k hk,change_H]

theorem Profile.transfer (hl : Profile m f L) (hm : Prim m) (hf : f ≠ 0)
    (hd : det m n ≠ 0) (h : Move n c p f g) : Profile (bend n p m) g L := by
  refine ⟨hl.pos, ?_⟩
  intro k hk
  rw [h.G_fan hm hf hd (by omega),hl.eq k hk,h.fan_height hf hd]
  ring

theorem Profile.remove (hl : Profile n f L) (hn : Prim n) (hf : f ≠ 0)
    (h : Move n c 1 f g) (hg : ¬bin n ∣ g) : Profile n g (rest L) := by
  refine ⟨rest_pos hl.pos, ?_⟩
  intro k _
  rw [h.G_eq hn hf,h.constant hn hf hg,hl.first,← Nat.cast_succ,hl.eq _ (Nat.succ_pos k),topSum,← h.height_eq,Nat.cast_succ]
  ring

def complement (n : V) (f : LP) (L : Multiset ℕ) := (width n f).toNat - largest L

theorem Profile.insert (hl : Profile n f L) (hr : Profile (-n) f R) (hn : Prim n)
    (hf : f ≠ 0) (h : Move n c 1 f g) (hs : ¬bin n ∣ f) (hg : ¬bin n ∣ g) :
    Profile (-n) g (attachPart (complement n f L) R) := by
  refine ⟨attach_pos hr.pos _, ?_⟩
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hw := hl.bounds hr hn hf hs
  have hx : largest R ≤ complement n f L := by unfold complement; omega
  have hw' : (complement n f L : ℤ) = -H n f - H (-n) f - largest L := by unfold complement; unfold width at *; omega
  rw [G_opposite hn (h.ne hf),h.G_eq hn hf,h.constant hn hf hg,hl.first,Nat.cast_succ,
      show -((i:ℤ)+1)+1 = -i by omega,← G_opposite hn hf,hr.all hn.neg hf (not_flip hs),
      ← h.top_eq,topSum_attach hr.pos hx,hw']
  ring

theorem profile_nil (hn : Prim n) (hf : f ≠ 0) (he : Edge n 0 f) : Profile n f 0 := by
  refine ⟨empty_pos, ?_⟩
  intro k _
  rw [G_tail n hf (by rw [he.order hn]; omega),he.order hn,empty_topSum]
  simp

theorem profile_one (hn : Prim n) (hf : f ≠ 0) (he : Edge n 1 f) : Profile n f {1} := by
  refine ⟨by simp [Positive], ?_⟩
  intro k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [G_tail n hf (by rw [he.order hn]; omega),he.order hn,topSum_single,add_comm]

theorem profile_bin (hn : Prim n) (hm : Prim m) :
    Profile m (bin n) (if det m n = 0 then {1} else 0) := by
  split
  case isTrue hd =>
    apply profile_one hm (bin_ne _)
    rcases hn.eq_or_neg hm hd with rfl|rfl
    · rw [Edge,(level_bin _).face_eq]; exact Strip.of_bin _
    have hl : Level (-n) 0 (bin n) := by simpa [level_iff,cut_neg] using (level_bin n).cut_eq
    rw [Edge,hl.face_eq]
    exact (Strip.of_bin _).flip
  apply profile_nil hm (bin_ne _)
  unfold Edge
  rcases lt_or_gt_of_ne ‹det m n ≠ 0› with h|h
  · rw [face_bin_neg h]; exact Strip.of_mon _ _
  rw [face_bin_pos h]
  exact ⟨0,by simp⟩

def Profiled (f : LP) := ∀ m, Prim m → ∃ L, Profile m f L

theorem Profiled.step (r : Profiled f) (hn : Prim n) (hf : f ≠ 0) (h : Move n c 1 f g)
    (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) : Profiled g := by
  intro m hm
  by_cases hd : det m n = 0
  · obtain ⟨L,hl⟩ := r n hn
    obtain ⟨R,hr⟩ := r _ hn.neg
    rcases hn.eq_or_neg hm hd with rfl|rfl
    · exact ⟨_,hl.remove hn hf h ht⟩
    exact ⟨_,hl.insert hr hn hf h hs ht⟩
  obtain ⟨L,hl⟩ := r _ (hm.bend n (-1))
  have ht := hl.transfer (hm.bend n (-1)) hf (n := n) (by rwa [bend_det]) h
  rw [show bend n 1 (bend n (-1) m) = m from (fan n 1).apply_symm_apply m] at ht
  exact ⟨_,ht⟩

theorem StrictPath.profiled (h : StrictPath f) : Profiled f := by
  induction h
  case start hn => exact fun m hm => ⟨_,profile_bin hn hm⟩
  case translate hf u ih =>
    intro m hm
    obtain ⟨L,hl⟩ := ih m hm
    exact ⟨_,hl.translate hm hf.ne u⟩
  case linear hf e ih =>
    intro m hm
    obtain ⟨L,hl⟩ := ih _ (hm.lift e.symm)
    exact ⟨L,by simpa using hl.basis (hm.lift e.symm) hf.ne e⟩
  case step hf hn h hs ht ih => exact ih.step hn hf.ne h hs ht

open scoped Classical in
def parts (n : V) (f : LP) :=
  if h : Prim n ∧ ∃ L, Profile n f L then h.2.choose else 0

theorem parts_eq_zero (hn : ¬Prim n) (f : LP) : parts n f = 0 := by
  simp [parts, hn]

theorem Profile.parts_eq (hl : Profile n f L) (hn : Prim n) : parts n f = L := by
  have he : Prim n ∧ ∃ L, Profile n f L := ⟨hn,_,hl⟩
  rw [parts,dite_eq_left he]
  exact Profile.unique he.2.choose_spec hl

theorem StrictPath.profile (h : StrictPath f) (hn : Prim n) : Profile n f (parts n f) := by
  obtain ⟨_,hl⟩ := h.profiled _ hn
  rwa [hl.parts_eq hn]

theorem StrictPath.edge (h : StrictPath f) (hn : Prim n) : Edge n (parts n f).sum f := by
  obtain ⟨k,hk⟩ := h.regular _ hn
  have he := ((h.profile hn).size h.ne).symm.trans (hk.order hn)
  rwa [show (parts n f).sum = k by omega]

theorem parts_pos (n : V) (f : LP) : Positive (parts n f) := by
  unfold parts
  split
  case isTrue h => exact h.2.choose_spec.pos
  exact empty_pos

end MirrorPeriods.Triangles.ZM

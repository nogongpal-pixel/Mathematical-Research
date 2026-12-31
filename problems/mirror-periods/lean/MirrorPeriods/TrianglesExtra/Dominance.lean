module

public import MirrorPeriods.TrianglesExtra.Mutable

/-!
# A comparison principle for all primitive directions and positive slopes
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- A comparison of initial heights and all positive integer weighted orders.
Only nonzero Laurent polynomials are compared. -/
structure Dominates (f g : LP) : Prop where
  left : f ≠ 0
  right : g ≠ 0
  low : ∀ m, Prim m → H m f ≤ H m g
  jet : ∀ m, Prim m → ∀ q : ℤ, 0 < q → G m q f ≤ G m q g

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Dominates.signed (h : Dominates f g) (hn : Prim n) (hs : ¬bin n ∣ f)
    (p : ℤ) : G n p f ≤ G n p g := by
  rcases lt_trichotomy p 0 with hp|hp|hp
  · simpa only [G_opposite hn h.left,G_opposite hn h.right,neg_neg] using
    h.jet (-n) hn.neg (-p) (by omega)
  · rw [hp,G_zero hn h.left,G_zero hn h.right,(ord_zero hn h.left).mpr hs]
    exact ord_nonneg _ _
  exact h.jet n hn p hp

theorem Dominates.lift {x : LP} (h : Dominates f g) (hn : Prim n)
    (hs : ¬bin n ∣ f) (hx : Move n c p f x) : ∃ y, Move n c p g y := by
  rw [move_exists_iff,← le_G hn h.right]
  apply le_trans _ (h.signed hn hs p)
  rw [le_G hn h.left]
  exact (move_exists_iff _ _ _ _).mp ⟨_,hx⟩

theorem Dominates.parallel {x y : LP} (h : Dominates f g) (hn : Prim n)
    (hs : ¬bin n ∣ f) (hx : Move n c p f x) (hy : Move n c p g y) (q : ℤ) :
    G n q x ≤ G n q y := by
  rw [hx.G_eq hn h.left,hy.G_eq hn h.right]
  exact add_le_add_right (h.signed hn hs _) _

theorem Dominates.other {x y : LP} (h : Dominates f g) (hm : Prim m) (hd : det m n ≠ 0)
    (hx : Move n c p f x) (hy : Move n c p g y) : H m x ≤ H m y ∧
      ∀ q : ℤ, 0 < q → G m q x ≤ G m q y := by
  let u := bend n (-p) m
  have hu : Prim u := hm.bend _ _
  have he : bend n p u = m := (fan n p).apply_symm_apply m
  have hd' : det u n ≠ 0 := by rwa [show det u n = det m n from bend_det _ _ _]
  constructor
  · rw [← he,hx.fan_height h.left hd',hy.fan_height h.right hd']
    exact add_le_add_right (h.low u hu) _
  intro q hq
  rw [← he,hx.G_fan hu h.left hd' hq,hy.G_fan hu h.right hd' hq]
  exact add_le_add_right (h.jet u hu q hq) _

theorem Dominates.move {x y : LP} (h : Dominates f g) (hn : Prim n)
    (hs : ¬bin n ∣ f) (hx : Move n c p f x) (hy : Move n c p g y) : Dominates x y := by
  refine ⟨hx.ne h.left,hy.ne h.right,?_,?_⟩
  · intro m hm
    by_cases hd : det m n = 0
    · rcases hn.eq_or_neg hm hd with he|he <;> subst m
      · rw [← hx.height_eq,← hy.height_eq]; exact h.low _ hn
      rw [← hx.top_eq,← hy.top_eq]; exact h.low _ hn.neg
    exact (h.other hm hd hx hy).1
  intro m hm q hq
  by_cases hd : det m n = 0
  · rcases hn.eq_or_neg hm hd with he|he <;> subst m
    · exact h.parallel hn hs hx hy q
    rw [G_opposite hn (hx.ne h.left),G_opposite hn (hy.ne h.right)]
    exact h.parallel hn hs hx hy _
  exact (h.other hm hd hx hy).2 q hq

theorem Dominates.translate (h : Dominates f g) (u : V) : Dominates (mon u*f) (mon u*g) := by
  refine ⟨mul_ne_zero (mon_ne _) h.left,mul_ne_zero (mon_ne _) h.right,?_,?_⟩
  · intro m hm
    rw [H_translation _ _ h.left,H_translation _ _ h.right]
    exact add_le_add_right (h.low m hm) _
  intro m hm q hq
  rw [G_translation hm h.left,G_translation hm h.right]
  exact add_le_add_right (h.jet m hm q hq) _

theorem Dominates.basis (h : Dominates f g) (e : V ≃+ V) :
    Dominates (change e f) (change e g) := by
  have hh (x : LP) := map_ne_zero_iff (x := x) (change e) (change e).injective
  refine ⟨(hh _).mpr h.left,(hh _).mpr h.right,?_,?_⟩
  · intro m hm
    rw [← relift e m,change_H,change_H]
    exact h.low _ (hm.lift _)
  intro m hm q hq
  rw [← relift e m,G_change (hm.lift e.symm) h.left,G_change (hm.lift e.symm) h.right]
  exact h.jet _ (hm.lift _) q hq

theorem support_eq_zero (h : ∀ n, Prim n → 0 ≤ H n f) (hu : u ∈ f.coeff.support) : u = 0 := by
  have hs (m : V) (hm : Prim m) : height m u = 0 := by
    have h₁ := h _ hm.neg
    have h₂ := h m hm
    have h₃ := H_le m hu
    have h₄ := le_top m hu
    omega
  exact Prod.ext (by simpa using hs ex prim_ex) (by simpa using hs ey prim_ey)

theorem constant_of_heights (h : ∀ n, Prim n → 0 ≤ H n f) : f = f.coeff 0 • (1:LP) := by
  apply ext_coeff
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hz : f.coeff u = 0 := not_ne_iff.mp fun he => hu (support_eq_zero h (Finsupp.mem_support_iff.mpr he))
  simp [coeff_one,Ne.symm hu,hz]

theorem Dominates.factor (h : Dominates f g) (hd : f ∣ g) : ∃ z : ℂ, g = z • f := by
  obtain ⟨u,rfl⟩ := hd
  have hu := right_ne_zero_of_mul h.right
  have hp (m : V) (hm : Prim m) : 0 ≤ H m u := by
    have hs := h.low m hm
    rw [H_mul m h.left hu] at hs
    omega
  refine ⟨u.coeff 0,?_⟩
  conv_lhs => rhs; rw [constant_of_heights hp]
  rw [mul_smul_comm,mul_one]

theorem Dominates.bin_dvd (hn : Prim n) (h : Dominates (bin n) g) : bin n ∣ g := by
  have h₁ := h.low n hn
  have h₂ := h.low _ hn.neg
  rw [H_bin,det_self,min_self] at h₁
  rw [H_bin,neg_det,det_self,neg_zero,min_self] at h₂
  have hl : Level n 0 g := by
    intro u hu
    have hx := H_le n hu
    have hy := le_top n hu
    omega
  have hs : 1 ≤ G n 1 (bin n) := (le_G hn h.left).mpr (jet_bin _ _)
  have hw := (le_G hn h.right).mp (hs.trans (h.jet _ hn 1 one_pos)) 0
  simpa [Vanish,hl.cut_eq] using hw

theorem Dominates.translate_back (h : Dominates (mon u*f) g) :
    Dominates f (mon (-u)*g) := by
  have ht := h.translate (-u)
  simpa only [← mul_assoc,mon_mul,neg_add_cancel,mon_zero,one_mul] using ht

theorem Dominates.basis_back {e : V ≃+ V} (h : Dominates (change e f) g) :
    Dominates f (change e.symm g) := by
  simpa only [change_inverse] using h.basis e.symm

theorem StrictPath.divides (hf : StrictPath f) (h : Dominates f g) : f ∣ g := by
  induction hf generalizing g
  case start hn => exact h.bin_dvd hn
  case translate hp u ih =>
    rw [mul_dvd_of_unit (mon_unit _)]
    exact (mon_unit (-u)).dvd_mul_left.mp (ih h.translate_back)
  case linear hp e ih =>
    have ht := map_dvd (change e) (ih h.basis_back)
    rw [show change e (change e.symm g) = g from change_inverse e.symm g] at ht
    exact ht
  case step hp hn hm hs ht ih =>
    obtain ⟨y,hy⟩ := h.lift hn ht hm.symm
    have hd := ih (h.move hn ht hm.symm hy)
    exact hm.symm.symm.persist hy.symm hn ht hd

theorem StrictPath.rigidity (hf : StrictPath f) (h : Dominates f g) : ∃ z : ℂ, g = z • f := by
  exact h.factor (hf.divides h)

theorem StrictPath.unique (hf : StrictPath f) (hg : StrictPath g)
    (h : Dominates f g) : f = g := by
  obtain ⟨u,hu⟩ := hf.divides h
  rw [hu] at hg
  obtain ⟨v,hv⟩ := hf.unit_factor hg
  rw [hv] at hu
  have hs (m : V) (hm : Prim m) : 0 ≤ H m (mon v) := by
    have he := h.low m hm
    rw [hu,H_mul _ hf.ne (mon_ne _)] at he
    omega
  have he := support_eq_zero (u := v) hs (Finsupp.mem_support_iff.mpr (by simp [mon_coeff]))
  rw [hu,he,mon_zero,mul_one]

end MirrorPeriods.Triangles.ZM

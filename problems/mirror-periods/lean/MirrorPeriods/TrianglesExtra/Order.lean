module

public import MirrorPeriods.TrianglesExtra.Shear

/-!
# Intrinsic integer weighted orders and strict transforms
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def score (n : V) (p : ℤ) (f : LP) (j : ℤ) := ord n (cut n j f) + p*j

def G (n : V) (p : ℤ) (f : LP) : ℤ :=
  if h : (slices n f).Nonempty then (slices n f).inf' h (score n p f) else 0

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem slices_pos (n : V) (hf : f ≠ 0) : (slices n f).Nonempty := by
  exact ⟨_,mem_slices.mpr (first n hf).atRow⟩

theorem G_le (p : ℤ) (h : cut n j f ≠ 0) : G n p f ≤ ord n (cut n j f) + p*j := by
  have hj := mem_slices.mpr h
  rw [G,dite_eq_left (show (slices n f).Nonempty from ⟨j,hj⟩)]
  exact inf'_le _ hj

theorem G_attained (n : V) (p : ℤ) (hf : f ≠ 0) :
    ∃ j, cut n j f ≠ 0 ∧ G n p f = ord n (cut n j f) + p*j := by
  obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' (slices_pos n hf) (score n p f)
  rw [G,dite_eq_left (slices_pos n hf)]
  exact ⟨j,mem_slices.mp hj,he⟩

theorem le_G (hn : Prim n) (hf : f ≠ 0) : t ≤ G n p f ↔ Jet n p t f := by
  constructor
  · intro ht j
    by_cases hj : cut n j f = 0
    · rw [hj]; exact Vanish.zero _ _
    rw [vanish_iff hn hj]
    exact sub_le_iff_le_add.mpr (ht.trans (G_le p hj))
  intro h
  obtain ⟨j,hj,he⟩ := G_attained n p hf
  rw [he,← sub_le_iff_le_add]
  exact (vanish_iff hn hj).mp (h j)

theorem jet_G (hn : Prim n) (p : ℤ) (f : LP) : Jet n p (G n p f) f := by
  by_cases h : f = 0
  · subst f; exact Jet.zero _ _ _
  exact (le_G hn h).mp le_rfl

theorem G_zero (hn : Prim n) (hf : f ≠ 0) : G n 0 f = ord n f := by
  apply le_antisymm
  · rw [← vanish_iff hn hf, ← jet_zero_slope]; exact jet_G hn 0 f
  rw [le_G hn hf,jet_zero_slope,vanish_iff hn hf]

theorem weighted_ext {x y : ℤ} (h : ∀ t : ℤ, t ≤ x ↔ t ≤ y) : x = y := by
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem G_opposite (hn : Prim n) (hf : f ≠ 0) (p : ℤ) : G (-n) p f = G n (-p) f := by
  apply weighted_ext
  intro i
  rw [le_G hn.neg hf,jet_opposite,le_G hn hf]

theorem G_translation (hn : Prim n) (hf : f ≠ 0) (p : ℤ) (u : V) :
    G n p (mon u * f) = p*height n u + G n p f := by
  apply weighted_ext
  intro i
  rw [le_G hn (mul_ne_zero (mon_ne u) hf),← sub_le_iff_le_add',le_G hn hf]
  convert translation_jet (q := p) (n := n) (f := f) (t := i-p*height n u) u using 2
  rw [add_sub_cancel]

theorem G_change (hn : Prim n) (hf : f ≠ 0) (p : ℤ) (e : V ≃+ V) :
    G (liftNormal e n) p (change e f) = G n p f := by
  apply weighted_ext
  intro i
  rw [le_G (hn.lift e) ((map_ne_zero_iff _ (change _).injective).mpr hf),change_jet _ hn,le_G hn hf]

theorem Move.G_eq (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0) (q : ℤ) :
    G n q g = c + G n (q+p) f := by
  apply weighted_ext
  intro i
  rw [le_G hn (h.ne hf),← sub_le_iff_le_add',le_G hn hf]
  simpa only [sub_add_cancel] using h.jet hn q (i-c)

theorem Move.G_fan (h : Move n c p f g) (hm : Prim m) (hf : f ≠ 0)
    (hd : det m n ≠ 0) (hq : 0 < q) :
    G (bend n p m) q g = q*(c * min (det m n) 0) + G m q f := by
  apply weighted_ext
  intro i
  rw [le_G (hm.bend n p) (h.ne hf),← sub_le_iff_le_add',le_G hm hf]
  simpa only [add_sub_cancel] using h.fan_jet (t := i-q*(c*min (det m n) 0)) hm hd hq

theorem G_slope (hn : Prim n) (hf : f ≠ 0) (p : ℤ) (hq : 0 ≤ q) :
    G n p f + q*H n f ≤ G n (p+q) f := by
  exact (le_G hn hf).mpr ((jet_G hn p f).step (low_H n f) hq)

theorem G_floor (hn : Prim n) (hf : f ≠ 0) (hp : 0 ≤ p) : p*H n f ≤ G n p f := by
  exact (le_G hn hf).mpr ((low_H n f).jet hp)

theorem G_upper (n : V) (hf : f ≠ 0) (p : ℤ) :
    G n p f ≤ ord n (face n f) + p * H n f := by
  exact G_le p (face_ne n hf)

theorem G_concave (n : V) (hf : f ≠ 0) (p : ℤ) :
    G n (p-1) f + G n (p+1) f ≤ 2 * G n p f := by
  obtain ⟨j,hj,he⟩ := G_attained n p hf
  linarith only [he,G_le (p-1) hj,G_le (p+1) hj]

theorem G_tail (n : V) (hf : f ≠ 0) (hp : ord n (face n f) ≤ p) :
    G n p f = ord n (face n f) + p * H n f := by
  refine le_antisymm (G_upper n hf p) ?_
  obtain ⟨j,hj,he⟩ := G_attained n p hf
  rw [he]
  by_cases hh : j = H n f
  · subst j; exact le_rfl
  have hk := low_iff.mp (low_H n f) j (mem_slices.mpr hj)
  have hq := mul_le_mul_of_nonneg_left (show H n f + 1 ≤ j by omega) ((ord_nonneg n _).trans hp)
  linarith only [hp,hq,ord_nonneg n (cut n j f)]

theorem Move.order_shift (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0) :
    ord n g = c + G n p f := by
  simpa only [G_zero hn (h.ne hf),zero_add] using h.G_eq hn hf 0

theorem scale_strict (hn : Prim n) (p : ℤ) :
    ∃ g, Move n (-G n p f) p f g := by
  rw [move_exists_iff,neg_neg]
  exact jet_G hn _ _

theorem Move.no_factor (h : Move n (-G n p f) p f g) (hn : Prim n) (hf : f ≠ 0) :
    ¬ bin n ∣ g := by
  rw [← ord_zero hn (h.ne hf), h.order_shift hn hf,neg_add_cancel]

theorem strict_exists (hn : Prim n) (hf : f ≠ 0) (p : ℤ) :
    ∃ c g, Move n c p f g ∧ ¬ bin n ∣ g := by
  obtain ⟨g,hg⟩ := scale_strict (f := f) hn p
  exact ⟨_,_,hg,hg.no_factor hn hf⟩

theorem Move.constant (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0)
    (hg : ¬ bin n ∣ g) : c = -G n p f := by
  have hv := (ord_zero hn (h.ne hf)).mpr hg
  rw [h.order_shift hn hf] at hv
  omega

theorem Move.strict_unique (hn : Prim n) (hf : f ≠ 0)
    (hg : ¬ bin n ∣ g) (hh : ¬ bin n ∣ h) (u : Move n c p f g) (v : Move n d p f h) : g = h := by
  rw [u.constant hn hf hg] at u
  rw [v.constant hn hf hh] at v
  exact u.unique v

end MirrorPeriods.Triangles.ZM

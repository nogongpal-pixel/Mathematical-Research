module

public import MirrorPeriods.TrianglesExtra.Order

/-!
# Divisibility and primality through strict mutation
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem cancel_bin (hn : Prim n) (hf : ¬bin n ∣ f) (hd : f ∣ bin n*g) : f ∣ g := by
  obtain ⟨v,hv⟩ := hd
  have h : bin n ∣ f*v := ⟨_,hv.symm⟩
  obtain ⟨u,rfl⟩ := ((prime_bin hn).dvd_or_dvd h).resolve_left hf
  rw [mul_left_comm] at hv
  exact ⟨u,mul_left_cancel₀ (bin_ne n) hv⟩

theorem cancel_bin_pow (hn : Prim n) (hf : ¬bin n ∣ f) (k : ℕ)
    (hd : f ∣ bin n^k*g) : f ∣ g := by
  induction k with
  | zero => simpa using hd
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hd
    exact ih (cancel_bin hn hf hd)

theorem Scale.persist (hs : Scale n c f g) (hn : Prim n) (hx : ¬bin n ∣ h)
    (hd : h ∣ f) : h ∣ g := by
  apply cancel_bin_pow hn hx (-c).toNat
  rw [← hs.signed]
  exact dvd_mul_of_dvd_right hd _

theorem Move.persist {x y : LP} (h : Move n c p f g) (hm : Move n d p x y)
    (hn : Prim n) (hg : ¬bin n ∣ g) (hd : f ∣ x) : g ∣ y := by
  obtain ⟨z,rfl⟩ := hd
  by_cases hz : z = 0
  · subst z
    rw [mul_zero] at hm
    rw [hm.unique (Move.zero _ _ _)]
    exact dvd_zero _
  obtain ⟨r,w,hw,_⟩ := strict_exists hn hz p
  exact ((h.mul hw).compare hm).persist hn hg (dvd_mul_right _ _)

/-- Primality is preserved by removing exactly the common moving factor. -/
theorem Move.prime (h : Move n c p f g) (hn : Prim n) (hf : Prime f)
    (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) : Prime g := by
  refine ⟨h.ne hf.ne_zero,?_,?_⟩
  · intro hu
    apply hf.not_isUnit
    exact isUnit_iff_dvd_one.mpr (h.symm.persist (level_fixed (level_one n) _) hn hs hu.dvd)
  intro x y hd
  obtain ⟨u,hu⟩ := scale_strict (f := x) hn (-p)
  obtain ⟨v,hv⟩ := scale_strict (f := y) hn (-p)
  have hvd := h.symm.persist (hu.mul hv) hn hs hd
  have rev : Move n (-(-c)) (-(-p)) f g := h.symm.symm
  exact (hf.dvd_or_dvd hvd).imp (rev.persist hu.symm hn ht) (rev.persist hv.symm hn ht)

theorem prime_translate (u : V) (hf : Prime f) : Prime (mon u * f) := by
  exact prime_mul_iff.mpr (Or.inr ⟨mon_unit _,hf⟩)

theorem prime_change (e : V ≃+ V) (hf : Prime f) : Prime (change e f) := by
  exact (MulEquiv.prime_iff _).mpr hf

theorem Move.factors (hn : Prim n) (hf : f ≠ 0) (hh : Move n c p f g)
    {u : LP} (hu : Move n d p f u) (ht : ¬bin n ∣ u) :
    ∃ k : ℕ, g = bin n^k * u := by
  have hd := hu.constant hn hf ht
  have h₀ := ord_nonneg n g
  rw [hh.order_shift hn hf] at h₀
  exact ⟨_,hh.unique (hu.mono (show d ≤ c by omega))⟩

theorem not_flip (h : ¬bin n ∣ f) : ¬bin (-n) ∣ f := by
  rw [bin_neg,mul_dvd_of_unit (mon_unit _)]
  exact h

theorem change_shear_bin (n : V) (p : ℤ) : change (shear n p) (bin n) = bin n := by
  rw [bin,map_add,map_one,change_mon]
  rw [show shear n p (tan n) = tilt n p (tan n) by rfl,tilt]
  simp

theorem not_shifted (h : ¬bin n ∣ f) (c p : ℤ) : ¬bin (-n) ∣ shifted n c p f := by
  apply not_flip
  rw [shifted,(mon_unit _).dvd_mul_left]
  intro he
  apply h
  have ha := map_dvd (change (shear n p).symm) he
  rw [change_inverse,show (shear n p).symm = shear n (-p) by ext u <;> rfl,change_shear_bin] at ha
  exact ha

theorem bin_level_move (n : V) (p : ℤ) : Move n (-1) p (bin n) 1 := by
  apply (level_bin n).move
  simpa using (Scale.of_nat n 1 1).symm

/-- Paths of strict transforms, in coordinates that may be changed at each step.
The elementary move has unit slope. Arbitrary integral slopes are derived below. -/
inductive StrictPath : LP → Prop
  | start {n : V} (hn : Prim n) : StrictPath (bin n)
  | translate {f : LP} (hf : StrictPath f) (u : V) : StrictPath (mon u * f)
  | linear {f : LP} (hf : StrictPath f) (e : V ≃+ V) : StrictPath (change e f)
  | step {n : V} {c : ℤ} {f g : LP} (hf : StrictPath f) (hn : Prim n)
      (h : Move n c 1 f g) (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) : StrictPath g

theorem StrictPath.prime (hf : StrictPath f) : Prime f := by
  induction hf
  · exact prime_bin ‹_›
  · exact prime_translate _ ‹_›
  · exact prime_change _ ‹_›
  case step hn h hs ht ih => exact h.prime hn ih hs ht

theorem StrictPath.ne (hf : StrictPath f) : f ≠ 0 := by
  exact hf.prime.ne_zero

theorem StrictPath.negative (hf : StrictPath f) (hn : Prim n)
    (h : Move n c (-1) f g) (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) : StrictPath g := by
  have h₁ := h.reverse_tangent
  rw [neg_neg] at h₁
  exact ((hf.linear _).translate _).step hn.neg h₁ (not_shifted hs _ _) (not_flip ht)

theorem StrictPath.move (hf : StrictPath f) (hn : Prim n)
    (h : Move n c p f g) (hs : ¬bin n ∣ f) (ht : ¬bin n ∣ g) : StrictPath g := by
  induction p using Int.induction_on generalizing g c
  · have he := Move.strict_unique hn hf.ne hs ht (Move.refl n f) h
    exact he ▸ hf
  case succ i ih =>
    obtain ⟨d,u,hu,hu'⟩ := strict_exists hn hf.ne i
    have h₁ := hu.symm.trans h
    rw [neg_add_cancel_left] at h₁
    exact (ih hu hu').step hn h₁ hu' ht
  case pred i ih =>
    obtain ⟨d,u,hu,hu'⟩ := strict_exists hn hf.ne (-(i:ℤ))
    have h₁ := hu.symm.trans h
    rw [sub_eq_add_neg (- (i:ℤ)),neg_add_cancel_left] at h₁
    exact (ih hu hu').negative hn h₁ hu' ht

end MirrorPeriods.Triangles.ZM

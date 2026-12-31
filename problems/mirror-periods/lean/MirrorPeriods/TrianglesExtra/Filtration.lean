module

public import MirrorPeriods.TrianglesExtra.Weighted

/-!
# Preservation of weighted boundary jets in a transverse positive direction
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- Clear a sufficiently large common binomial denominator.
The integer c is allowed to depend on the summand. -/
def Cleared (n m : V) (p q t : ℤ) (f : LP) :=
  ∃ c g, Move n c p f g ∧ Jet m q t g

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Cleared.jet (h : Cleared n m p q t f) (hm : 0 < det m n) (hq : 0 < q)
    (hf : Move n c p f g) : Jet m q t g := by
  obtain ⟨d,u,hu,ju⟩ := h
  exact ((hu.compare hf).transverse hm hq).mp ju

theorem Cleared.add (hm : 0 < det m n) (hq : 0 < q)
    (hf : Cleared n m p q t f) (hg : Cleared n m p q t g) : Cleared n m p q t (f+g) := by
  obtain ⟨c,x,hx,jx⟩ := hf
  obtain ⟨d,y,hy,jy⟩ := hg
  refine ⟨_,_,(hx.mono (le_max_left c d)).add (hy.mono (le_max_right c d)),?_⟩
  exact ((jet_cancel_pow hm hq _).mpr jx).add ((jet_cancel_pow hm hq _).mpr jy)

theorem Cleared.smul (hf : Cleared n m p q t f) (z : ℂ) : Cleared n m p q t (z • f) := by
  obtain ⟨_,_,hf,hj⟩ := hf
  exact ⟨_,_,hf.smul z,hj.smul z⟩

theorem Cleared.mul (hf : Cleared n m p q a f) (hg : Cleared n m p q b g) :
    Cleared n m p q (a+b) (f*g) := by
  obtain ⟨_,_,hf,hj⟩ := hf
  obtain ⟨_,_,hg,hk⟩ := hg
  exact ⟨_,_,hf.mul hg,hj.mul hk⟩

theorem Cleared.mono (hf : Cleared n m p q a f) (he : b ≤ a) : Cleared n m p q b f := by
  obtain ⟨_,_,hf,hj⟩ := hf
  exact ⟨_,_,hf,hj.mono he⟩

theorem Cleared.pow (hf : Cleared n m p q a f) (k : ℕ) :
    Cleared n m p q (k*a) (f^k) := by
  obtain ⟨_,_,hf,hj⟩ := hf
  exact ⟨_,_,hf.pow k,hj.pow k⟩

theorem Cleared.sum (hm : 0 < det m n) (hq : 0 < q) {ι : Type*} {s : Finset ι} {u : ι → LP}
    (h : ∀ i ∈ s, Cleared n m p q t (u i)) : Cleared n m p q t (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by rw [sum_empty]; exact Move.zero _ _ _,Jet.zero _ _ _⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact Cleared.add hm hq (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem cleared_mon (n m u : V) (p q : ℤ) : Cleared n m p q (q*height m u) (mon u) := by
  refine ⟨-(p*height n u),mon u,(level_mon n u).move ?_,jet_mon _ _ _⟩
  rw [neg_add_cancel]
  exact Scale.refl _ _

theorem cleared_level (hm : 0 < det m n) (hq : 0 < q) (hl : Level m j f) (p : ℤ) :
    Cleared n m p q (q*j) f := by
  rw [expand f]
  apply Cleared.sum hm hq
  intro u hu
  rw [← hl u hu]
  exact (cleared_mon n m u p q).smul _

theorem jet_bin_error (hm : 0 < det m n) (hq : 0 < q) (k : ℕ) :
    Jet m q 1 (bin n^k - 1) := by
  have hh : Jet m q 1 (mon (tan n)) := (jet_mon _ _ _).mono (by
    rw [height_tan]; have := mul_pos hq hm; omega)
  induction k with
  | zero => rw [pow_zero,sub_self]; exact Jet.zero _ _ _
  | succ k ih =>
    rw [pow_succ',show bin n * bin n^k - 1 = bin n * (bin n^k-1) + mon (tan n) by
      unfold bin; ring]
    exact ((jet_cancel hm hq).mpr ih).add hh

theorem jet_pair (hm : 0 < det m n) (hq : 0 < q) (k l : ℕ) :
    Jet m q 1 (bin n^k + bin n^l * mon (tan m)) := by
  have hh : Jet m q 0 (mon (tan m)) := by simpa using jet_mon m (tan m) q
  have ht := (jet_bin_error hm hq l).mul hh
  rw [add_zero] at ht
  have hu := ((jet_bin_error hm hq k).add ht).add (jet_bin m q)
  convert hu using 1
  unfold bin
  ring

theorem cleared_bin (hm : 0 < det m n) (hq : 0 < q) (p : ℤ) :
    Cleared n m p q 1 (bin m) := by
  let r := p * height n (tan m)
  let c := max 0 (-r)
  have hc : 0 ≤ c := le_max_left _ _
  have he : 0 ≤ c + p*height n (tan m) := by dsimp [c,r]; omega
  have h₁ : Move n c p 1 (bin n^c.toNat) := by simpa using (level_fixed (level_one n) p).mono hc
  have h₂ := (level_mon n (tan m)).move (Scale.of_nonneg he n (mon (tan m)))
  exact ⟨_,_,h₁.add h₂,jet_pair hm hq _ _⟩

theorem Jet.clear (hm : 0 < det m n) (hq : 0 < q) (hf : Jet m q t f) (p : ℤ) :
    Cleared n m p q t f := by
  rw [split_rows m f]
  apply Cleared.sum hm hq
  intro j _
  obtain ⟨k,u,hk,hl,he⟩ := hf.split j
  rw [he]
  apply (((cleared_bin hm hq p).pow k).mul (cleared_level hm hq hl p)).mono
  simpa using hk

/-- Transport uses only finite polynomial identities and integer slopes. -/
theorem Move.transverse_jet (h : Move n c p f g) (hm : 0 < det m n) (hq : 0 < q) (t : ℤ) :
    Jet m q t f ↔ Jet m q t g := by
  exact ⟨fun hf => (hf.clear hm hq p).jet hm hq h,
         fun hg => (hg.clear hm hq (-p)).jet hm hq h.symm⟩

end MirrorPeriods.Triangles.ZM

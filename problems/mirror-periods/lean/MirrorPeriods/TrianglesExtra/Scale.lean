module

public import MirrorPeriods.TrianglesExtra.Prime

/-!
# Multiplication by signed powers without a choice of fraction field
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- The relation g = (1 + X^tan(n))^c f, with both sides Laurent polynomials. -/
def Scale (n : V) (c : ℤ) (f g : LP) : Prop :=
  ∃ i j : ℕ, (i:ℤ) - j = c ∧ bin n ^ i * f = bin n ^ j * g

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ}

theorem Scale.eqAt (h : Scale n c f g) (i j : ℕ) (he : (i:ℤ)-j = c) :
    bin n^i * f = bin n^j * g := by
  obtain ⟨a,b,ha,hb⟩ := h
  apply mul_left_cancel₀ (pow_ne_zero b (bin_ne n))
  rw [← mul_assoc,← pow_add,show b+i = j+a by omega,pow_add,mul_assoc,hb]
  rw [mul_left_comm]

theorem Scale.signed (h : Scale n c f g) :
    bin n ^ c.toNat * f = bin n ^ (-c).toNat * g := by
  exact h.eqAt _ _ (by omega)

theorem Scale.symm (h : Scale n c f g) : Scale n (-c) g f := by
  obtain ⟨a,b,ha,hb⟩ := h
  exact ⟨b,a,by omega,hb.symm⟩

theorem Scale.unique {z : LP} (h : Scale n c f g) (hz : Scale n c f z) : g = z := by
  apply mul_left_cancel₀ (pow_ne_zero (-c).toNat (bin_ne n))
  exact h.signed.symm.trans hz.signed

theorem Scale.refl (n : V) (f : LP) : Scale n 0 f f := by
  exact ⟨0,0,by omega,rfl⟩

theorem Scale.zero (n : V) (c : ℤ) : Scale n c 0 0 := by
  exact ⟨c.toNat,(-c).toNat,by omega,by simp⟩

theorem Scale.ne (h : Scale n c f g) (hf : f ≠ 0) : g ≠ 0 := by
  rintro rfl
  exact hf (h.symm.unique (Scale.zero _ _))

theorem Scale.zero_iff (h : Scale n c f g) : f = 0 ↔ g = 0 := by
  constructor
  · rintro rfl; exact h.unique (Scale.zero _ _)
  rintro rfl
  exact h.symm.unique (Scale.zero _ _)

theorem Scale.add (h : Scale n c f g) {x y : LP} (hx : Scale n c x y) :
    Scale n c (f+x) (g+y) := by
  refine ⟨c.toNat,(-c).toNat,by omega,?_⟩
  rw [mul_add,mul_add,h.signed,hx.signed]

theorem Scale.smul (h : Scale n c f g) (z : ℂ) : Scale n c (z • f) (z • g) := by
  refine ⟨c.toNat,(-c).toNat,by omega,?_⟩
  rw [mul_smul_comm,mul_smul_comm,h.signed]

theorem Scale.trans (hf : Scale n c f g) (hg : Scale n d g h) :
    Scale n (c+d) f h := by
  obtain ⟨i,j,hi,hj⟩ := hf
  obtain ⟨a,b,ha,hb⟩ := hg
  refine ⟨a+i,j+b,by omega,?_⟩
  rw [pow_add,mul_assoc,hj,mul_left_comm,hb,pow_add,mul_assoc]

theorem Scale.mul (hf : Scale n c f g) {x y : LP} (hx : Scale n d x y) :
    Scale n (c+d) (f*x) (g*y) := by
  obtain ⟨i,j,hi,hj⟩ := hf
  obtain ⟨a,b,ha,hb⟩ := hx
  refine ⟨i+a,j+b,by omega,?_⟩
  rw [pow_add,pow_add,mul_mul_mul_comm (bin n^i),mul_mul_mul_comm (bin n^j),hj,hb]

theorem Scale.pow (hf : Scale n c f g) (k : ℕ) : Scale n (k*c) (f^k) (g^k) := by
  induction k with
  | zero => simpa using Scale.refl n 1
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

theorem Scale.layer (h : Scale n c f g) (j : ℤ) : Scale n c (cut n j f) (cut n j g) := by
  refine ⟨c.toNat,(-c).toNat,by omega,?_⟩
  have he := congrArg (cut n j) h.signed
  simpa only [cut_mul ((level_bin n).pow _),sub_zero] using he

theorem Scale.sum {ι : Type*} {u v : ι → LP} {s : Finset ι}
    (hs : ∀ i ∈ s, Scale n c (u i) (v i)) : Scale n c (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  refine ⟨c.toNat,(-c).toNat,by omega,?_⟩
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun i hi => (hs i hi).signed

theorem Scale.of_nat (n : V) (k : ℕ) (f : LP) : Scale n k f (bin n^k * f) := by
  exact ⟨k,0,by omega, by simp⟩

theorem Scale.of_nonneg (hc : 0 ≤ c) (n : V) (f : LP) :
    Scale n c f (bin n^c.toNat * f) := by
  simpa [Int.toNat_of_nonneg hc] using Scale.of_nat n c.toNat f

theorem Scale.shift (hn : Prim n) (h : Scale n c f g) (hf : f ≠ 0) :
    ord n g = ord n f + c := by
  have hg := h.ne hf
  have he := congrArg (ord n) h.signed
  rw [ord_mul_bin hn hf, ord_mul_bin hn hg] at he
  omega

theorem Scale.vanish (hn : Prim n) (h : Scale n c f g) (a : ℤ) :
    Vanish n (a+c) g ↔ Vanish n a f := by
  by_cases hf : f = 0
  · rw [hf,h.zero_iff.mp hf]; exact iff_of_true (Vanish.zero _ _) (Vanish.zero _ _)
  rw [vanish_iff hn (h.ne hf),vanish_iff hn hf, h.shift hn hf, add_le_add_iff_right]

theorem scale_exists_iff : (∃ g, Scale n c f g) ↔ Vanish n (-c) f := by
  by_cases h : 0 ≤ c
  · exact iff_of_true ⟨_,Scale.of_nonneg h n f⟩ (Vanish.nonpos (by omega) _ _)
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,by simpa [Int.toNat_of_nonpos (le_of_not_ge h)] using hg.signed⟩
  rintro ⟨g,rfl⟩
  exact ⟨g,by simpa [Int.toNat_of_nonneg (show 0 ≤ -c by omega)] using (Scale.of_nat n (-c).toNat g).symm⟩

theorem Scale.level (h : Scale n c f g) (hl : Level n a f) : Level n a g := by
  rw [level_iff]
  have hs := h.layer a
  rw [hl.cut_eq] at hs
  exact hs.unique h

theorem Scale.of_zero (h : Scale n 0 f g) : f = g := by
  exact (Scale.refl _ _).unique h

theorem scale_iff_layers : Scale n c f g ↔ ∀ j, Scale n c (cut n j f) (cut n j g) := by
  refine ⟨fun h j => h.layer j,?_⟩
  intro h
  refine ⟨c.toNat,(-c).toNat,by omega,?_⟩
  apply cut_ext n
  intro j
  rw [cut_mul ((level_bin _).pow _),cut_mul ((level_bin _).pow _),sub_zero]
  exact (h j).signed

theorem Scale.mono (h : Scale n c f g) (hcd : c ≤ d) :
    Scale n d f (bin n^(d-c).toNat * g) := by
  have ht := h.trans (Scale.of_nonneg (sub_nonneg.mpr hcd) n g)
  simpa only [add_sub_cancel] using ht

end MirrorPeriods.Triangles.ZM

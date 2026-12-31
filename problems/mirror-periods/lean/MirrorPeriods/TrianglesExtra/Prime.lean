module

public import MirrorPeriods.TrianglesExtra.Width

/-!
# Reduction modulo a primitive edge binomial
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-- A representative at height zero for a transverse grading. -/
def Remainder (m n : V) (f : LP) : Prop :=
  ∃ g, Level m 0 g ∧ bin n ∣ f - g

variable {n m u v : V} {f g : LP} {a b i j : ℤ}

theorem Level.smul (hl : Level n a f) (c : ℂ) : Level n a (c • f) := by
  rw [level_iff,map_smul,hl.cut_eq]

theorem Level.neg (hl : Level n a f) : Level n a (-f) := by
  rw [level_iff,map_neg,hl.cut_eq]

theorem Remainder.add (hf : Remainder m n f) (hg : Remainder m n g) :
    Remainder m n (f+g) := by
  obtain ⟨u,hu,du⟩ := hf
  obtain ⟨v,hv,dv⟩ := hg
  refine ⟨u+v,hu.add hv,?_⟩
  rw [add_sub_add_comm]
  exact dvd_add du dv

theorem Remainder.smul (hf : Remainder m n f) (c : ℂ) : Remainder m n (c • f) := by
  obtain ⟨u,hu,p,hp⟩ := hf
  exact ⟨c • u,hu.smul _,c • p, by rw [← smul_sub,hp,mul_smul_comm]⟩

theorem Remainder.flip (hf : Remainder m n f) (h : bin n ∣ f+g) : Remainder m n g := by
  obtain ⟨u,hu,du⟩ := hf
  refine ⟨-u,hu.neg,?_⟩
  rw [show g - -u = (f+g) - (f-u) by ring]
  exact dvd_sub h du

theorem two_terms (n u : V) : bin n ∣ mon u + mon (u+tan n) := by
  exact ⟨mon u,by simp [bin, add_mul, add_comm]⟩

theorem remainder_mon (hm : det m n = 1) (v : V) : Remainder m n (mon v) := by
  generalize he : height m v = j
  induction j using Int.induction_on generalizing v
  · exact ⟨mon v,by simpa [he] using level_mon m v,by simp⟩
  case succ i ih =>
    apply (ih (v - tan n) (by simp [he,hm])).flip
    simpa using two_terms n (v-tan n)
  case pred i ih =>
    apply (ih (v + tan n) (by simp [he,hm])).flip
    rw [add_comm]; exact two_terms n v

theorem remainder (hm : det m n = 1) (f : LP) : Remainder m n f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of u => exact remainder_mon hm u
  | add f g hf hg => exact hf.add hg
  | smul c f hf =>
    exact hf.smul c

theorem Level.not_dvd (hl : Level m a f) (hm : det m n = 1) (hf : f ≠ 0) : ¬ bin n ∣ f := by
  intro h
  have hw := width_dvd m hf h
  rw [hl.width_eq,width_bin,hm,abs_one] at hw
  omega

/-- Primality in the complex Laurent ring, for an arbitrary primitive height. -/
theorem prime_bin (hn : Prim n) : Prime (bin n) := by
  refine ⟨bin_ne _, not_unit hn, ?_⟩
  intro f g h
  obtain ⟨m,hm⟩ := hn.dual
  obtain ⟨u,hu,du⟩ := remainder hm f
  obtain ⟨v,hv,dv⟩ := remainder hm g
  by_cases heu : u = 0
  · left; simpa [heu] using du
  by_cases hev : v = 0
  · right; simpa [hev] using dv
  exfalso
  apply (hu.mul hv).not_dvd hm (mul_ne_zero heu hev)
  rw [show u*v = f*g - ((f-u)*g + u*(g-v)) by ring]
  exact dvd_sub h (dvd_add (dvd_mul_of_dvd_left du _) (dvd_mul_of_dvd_right dv _))

theorem ord_mul (hn : Prim n) (hf : f ≠ 0) (hg : g ≠ 0) :
    ord n (f*g) = ord n f + ord n g := by
  simp only [ord, multiplicity_mul (prime_bin hn) (finite_order hn (mul_ne_zero hf hg)), Nat.cast_add]

theorem ord_zero (hn : Prim n) (hf : f ≠ 0) : ord n f = 0 ↔ ¬ bin n ∣ f := by
  have hv := vanish_iff (a := 1) hn hf
  simp only [Vanish,Int.toNat_one,pow_one] at hv
  have hp := ord_nonneg n f
  rw [hv]
  omega

theorem ord_unit (n : V) (hf : IsUnit f) : ord n f = 0 := by
  obtain ⟨u,rfl⟩ := hf
  simp [ord,multiplicity_of_unit_right]

theorem ord_bin (hn : Prim n) : ord n (bin n) = 1 := by
  simpa using ord_pow_bin hn 1

theorem ord_transverse (hn : Prim n) (h : det m n ≠ 0) : ord n (bin m) = 0 := by
  apply (ord_zero hn (bin_ne m)).mpr
  intro d
  have hx := width_dvd m (bin_ne m) d
  rw [width_bin,width_bin,det_self,abs_zero] at hx
  exact (abs_pos.mpr h).not_ge hx

theorem ord_mul_bin (hn : Prim n) (hf : f ≠ 0) (k : ℕ) :
    ord n (bin n ^ k * f) = k + ord n f := by
  rw [ord_mul hn (pow_ne_zero k (bin_ne n)) hf,ord_pow_bin hn]

theorem ord_unit_mul (hn : Prim n) (hf : IsUnit f) (hg : g ≠ 0) :
    ord n (f*g) = ord n g := by
  rw [ord_mul hn hf.ne_zero hg,ord_unit n hf,zero_add]

end MirrorPeriods.Triangles.ZM

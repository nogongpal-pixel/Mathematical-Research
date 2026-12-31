module

public import MirrorPeriods.TrianglesExtra.Univariate

/-!
# A finite Laurent realization of the fractional linear substitution
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def weightAxis (w : ℕ) : V := (-1,-(w:ℤ))

/-- In the chart with the new first coordinate negated, a monomial with exponent
u picks up the factor (-1)^u₁ (1+X)^(d-u₁-wu₂). -/
def term (w : ℕ) (d : ℤ) (u : V) : LP :=
  ((-1:ℂ)^u.1) • (mon u * bin ey ^ (d + height (weightAxis w) u).toNat)

def transform (w : ℕ) (d : ℤ) : LP →ₗ[ℂ] LP where
  toFun f := Finsupp.linearCombination ℂ (term w d) f.coeff
  map_add' f g := by rw [AddMonoidAlgebra.coeff_add,map_add]
  map_smul' z f := by rw [AddMonoidAlgebra.coeff_smul,map_smul]; rfl

def Fits (w : ℕ) (d : ℤ) (f : LP) := low (weightAxis w) (-d) f

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {i j d : ℤ} {r w : ℕ}
variable {e : ℤ}
@[simp] theorem height_weight (w : ℕ) (u : V) :
    height (weightAxis w) u = -u.1 - w*u.2 := by
  simp [height,weightAxis,sub_eq_add_neg]

theorem Fits.lower (hf : Fits w d f) (hu : u ∈ f.coeff.support) :
    0 ≤ d + height (weightAxis w) u := by
  have hh := low.le hf hu
  omega

theorem Fits.mul (hf : Fits w d f) (hg : Fits w e g) : Fits w (d+e) (f*g) := by
  rw [Fits,neg_add]
  exact low.mul hf hg

theorem Fits.div (h : Fits w d (f*g)) (hf : f ≠ 0) (he : H (weightAxis w) f = -e) :
    Fits w (d-e) g := by
  rw [Fits,show -(d-e) = -d - H (weightAxis w) f by omega]
  exact low_div hf h

theorem term_mul (hu : 0 ≤ d + height (weightAxis w) u)
    (hv : 0 ≤ e + height (weightAxis w) v) :
    term w (d+e) (u+v) = term w d u * term w e v := by
  rw [term,term,term,height_add,add_add_add_comm d e,Int.toNat_add hu hv,pow_add,
    Prod.fst_add,zpow_add₀ (by simp : (-1:ℂ) ≠ 0),smul_mul_assoc,mul_smul_comm,smul_smul,
    mul_mul_mul_comm (mon u),mon_mul]

@[simp] theorem transform_mon (w : ℕ) (d : ℤ) (u : V) : transform w d (mon u) = term w d u := by
  change Finsupp.linearCombination ℂ (term w d) (Finsupp.single u 1) = _
  rw [Finsupp.linearCombination_single,one_smul]

theorem transform_one (w : ℕ) (d : ℤ) : transform w d 1 = bin ey ^ d.toNat := by
  rw [← mon_zero,transform_mon]
  simp [term]

theorem transform_mul (hf : Fits w d f) (hg : Fits w e g) :
    transform w (d+e) (f*g) = transform w d f * transform w e g := by
  rw [expand f,expand g,sum_mul_sum,map_sum,map_sum,map_sum,sum_mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [map_sum]
  apply sum_congr rfl
  intro v hv
  rw [smul_mul_assoc,mul_smul_comm,mon_mul,map_smul,map_smul,transform_mon,
    term_mul (hf.lower hu) (hg.lower hv),map_smul,map_smul,transform_mon,transform_mon,
    smul_mul_assoc,mul_smul_comm]

theorem Fits.pow (hf : Fits w d f) (k : ℕ) : Fits w (k*d) (f^k) := by
  induction k
  · rw [pow_zero,Nat.cast_zero,zero_mul,Fits,neg_zero]; exact (level_one _).low
  case succ k ih =>
  rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
  exact ih.mul hf

theorem transform_pow (hf : Fits w d f) (k : ℕ) :
    transform w (k*d) (f^k) = transform w d f ^ k := by
  induction k
  · rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul,transform_one,Int.toNat_zero,pow_zero]
  case succ k ih =>
  rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,transform_mul (hf.pow k) hf,ih]

theorem term_level (w : ℕ) (d : ℤ) (u : V) : Level ey (height ey u) (term w d u) := by
  apply Level.smul
  simpa only [add_zero] using (level_mon ey u).mul ((level_bin ey).pow (d + height (weightAxis w) u).toNat)

theorem cut_transform (w : ℕ) (d i : ℤ) (f : LP) :
    cut ey i (transform w d f) = transform w d (cut ey i f) := by
  rw [expand f,map_sum,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro u _
  rw [map_smul,map_smul,map_smul,map_smul,cut_monomial,transform_mon]
  split
  case isTrue h => rw [← h,(term_level _ _ _).cut_eq,transform_mon]
  rw [(term_level w d u).other (Ne.symm ‹height ey u ≠ i›),map_zero]

theorem term_low (w : ℕ) (d : ℤ) (u : V) : low ex u.1 (term w d u) := by
  have hb := low_H ex (bin ey ^ (d + height (weightAxis w) u).toNat)
  rw [H_pow ex (bin_ne _),H_bin,show min 0 (det ex ey) = 0 by decide,mul_zero] at hb
  have hl := (level_mon ex u).low.mul hb
  rw [add_zero,ex_height] at hl
  intro i hi
  rw [term,map_smul,hl _ hi,smul_zero]

theorem low_transform (hf : low ex i f) (w : ℕ) (d : ℤ) :
    low ex i (transform w d f) := by
  intro j hj
  rw [expand f,map_sum,map_sum]
  apply sum_eq_zero
  intro u hu
  have he := hf.le hu
  rw [ex_height] at he
  rw [map_smul,transform_mon,map_smul,term_low _ _ _ _ (hj.trans_le he),smul_zero]

theorem fits_x (w : ℕ) : Fits w 1 (bin ey) := by
  rw [Fits,← le_H (bin_ne _),H_bin]
  simp [det,ey,weightAxis]

theorem fits_y (w : ℕ) : Fits w w (bin (-ex)) := by
  rw [Fits,← le_H (bin_ne _),H_bin]
  simp [det,ex,weightAxis]

theorem transform_x (w : ℕ) : transform w 1 (bin ey) = 1 := by
  rw [bin,map_add,transform_one,transform_mon,term]
  simp [ey,tan,bin]

theorem transform_y (w : ℕ) : transform w w (bin (-ex)) = bin ey ^ w + mon ey := by
  rw [bin,map_add,transform_one,transform_mon,term,show tan (-ex) = ey by decide]
  simp [height_weight,ey]

end MirrorPeriods.Triangles.ZM

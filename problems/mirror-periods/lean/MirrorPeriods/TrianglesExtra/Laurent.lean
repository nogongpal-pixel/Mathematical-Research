module

public import MirrorPeriods.TrianglesExtra.Lattice
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.Complex.Basic

/-!
# The rank two Laurent ring and height slices
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

abbrev LP := AddMonoidAlgebra ℂ V

def mon (u : V) : LP := .single u 1

def bin (n : V) : LP := 1 + mon (tan n)

variable {n m u v : V} {f g : LP} {a b i j : ℤ}

@[simp] theorem mon_zero : mon 0 = 1 := by
  rfl

@[simp] theorem mon_mul (u v : V) : mon u * mon v = mon (u+v) := by
  simp [mon,AddMonoidAlgebra.single_mul_single]

@[simp] theorem mon_ne (u : V) : mon u ≠ 0 := by
  simp [mon]

theorem mon_unit (u : V) : IsUnit (mon u) := by
  exact ⟨⟨mon u, mon (-u), by simp, by simp⟩,rfl⟩

theorem mon_pow (u : V) (k : ℕ) : mon u ^ k = mon ((k:ℤ) • u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mon_mul,Nat.cast_succ,add_smul,one_smul]

theorem mon_coeff (u v : V) : (mon u).coeff v = if u = v then 1 else 0 := by
  simp [mon,Finsupp.single_apply]

theorem coeff_one (v : V) : (1 : LP).coeff v = if (0:V) = v then 1 else 0 := by
  exact mon_coeff 0 v

theorem mon_coeff_mul (u v : V) (f : LP) : (mon u * f).coeff v = f.coeff (-u + v) := by
  simp [mon,AddMonoidAlgebra.coeff_single_mul_apply]

theorem expand (f : LP) : f = ∑ u ∈ f.coeff.support, f.coeff u • mon u := by
  refine (AddMonoidAlgebra.sum_coeff_single f).symm.trans ?_
  apply sum_congr rfl
  intro u _
  simp [mon]

theorem ext_coeff (h : ∀ u, f.coeff u = g.coeff u) : f = g := by
  exact AddMonoidAlgebra.ext (Finsupp.ext h)

theorem bin_ne (n : V) : bin n ≠ 0 := by
  intro h
  have he := congrArg (fun f : LP => f.coeff 0) h
  simp only [bin,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mon_coeff,coeff_one] at he
  split_ifs at he <;> simp_all

theorem bin_neg (n : V) : bin (-n) = mon (-tan n) * bin n := by
  simp [bin,mul_add,add_comm]

def cut (n : V) (j : ℤ) : LP →ₗ[ℂ] LP where
  toFun f := ⟨f.coeff.filter (fun u => height n u = j)⟩
  map_add' _ _ := AddMonoidAlgebra.ext (Finsupp.filter_add)
  map_smul' _ _ := AddMonoidAlgebra.ext (Finsupp.filter_smul)

theorem cut_coeff (n : V) (j : ℤ) (f : LP) (u : V) :
    (cut n j f).coeff u = if height n u = j then f.coeff u else 0 := by
  exact Finsupp.filter_apply (fun u => height n u = j) f.coeff u

theorem cut_ext (n : V) (h : ∀ j, cut n j f = cut n j g) : f = g := by
  apply ext_coeff
  intro u
  simpa [cut_coeff] using congrArg (fun z : LP => z.coeff u) (h (height n u))

theorem cut_monomial (n u : V) (j : ℤ) :
    cut n j (mon u) = if height n u = j then mon u else 0 := by
  apply ext_coeff
  intro v
  by_cases h : u = v
  · subst v; split <;> simp_all [cut_coeff,mon_coeff]
  split <;> simp [cut_coeff,mon_coeff,h]

theorem cut_neg (n : V) (f : LP) (j : ℤ) : cut (-n) j f = cut n (-j) f := by
  apply ext_coeff
  intro u
  simp [cut_coeff,neg_eq_iff_eq_neg]

theorem cut_mul_mon (n u : V) (j : ℤ) (f : LP) :
    cut n j (mon u * f) = mon u * cut n (j - height n u) f := by
  apply ext_coeff
  intro v
  simp only [cut_coeff,mon_coeff_mul,height_add,height_neg]
  simp only [show (-height n u+height n v = j-height n u) = (height n v = j) by exact propext (by omega)]

def Level (n : V) (j : ℤ) (f : LP) : Prop := ∀ u ∈ f.coeff.support, height n u = j

theorem level_iff : Level n j f ↔ cut n j f = f := by
  constructor
  · intro h
    apply ext_coeff
    intro u
    rw [cut_coeff]
    split
    · rfl
    exact Eq.symm (Classical.byContradiction fun hn => ‹height n u ≠ j› (h u (Finsupp.mem_support_iff.mpr hn)))
  intro h u hu
  by_contra hn
  rw [Finsupp.mem_support_iff,← h,cut_coeff,ite_eq_right hn] at hu
  exact hu rfl

theorem Level.cut_eq (h : Level n j f) : cut n j f = f := by
  exact level_iff.mp h

theorem Level.other (h : Level n j f) (he : i ≠ j) : cut n i f = 0 := by
  apply ext_coeff
  intro u
  rw [cut_coeff]
  by_cases hn : f.coeff u = 0
  · simp [hn]
  simp [h u (Finsupp.mem_support_iff.mpr hn), Ne.symm he]

theorem cut_level (n : V) (j : ℤ) (f : LP) : Level n j (cut n j f) := by
  rw [level_iff]
  apply ext_coeff
  intro u
  by_cases h : height n u = j <;> simp [cut_coeff,h]

theorem cut_mul (h : Level n a f) (j : ℤ) (g : LP) :
    cut n j (f*g) = f * cut n (j-a) g := by
  rw [expand f, sum_mul,sum_mul,map_sum]
  refine sum_congr rfl ?_
  intro u hu
  rw [smul_mul_assoc,map_smul,cut_mul_mon,h u hu,smul_mul_assoc]

theorem Level.mul (hf : Level n a f) (hg : Level n b g) : Level n (a+b) (f*g) := by
  rw [level_iff,cut_mul hf, add_sub_cancel_left,hg.cut_eq]

theorem Level.add (hf : Level n a f) (hg : Level n a g) : Level n a (f+g) := by
  rw [level_iff,map_add,hf.cut_eq,hg.cut_eq]

theorem level_mon (n u : V) : Level n (height n u) (mon u) := by
  simp [level_iff,cut_monomial]

theorem level_one (n : V) : Level n 0 1 := by
  simpa using level_mon n 0

theorem level_bin (n : V) : Level n 0 (bin n) := by
  exact (level_one n).add (by simpa using level_mon n (tan n))

theorem Level.pow (hf : Level n 0 f) (k : ℕ) : Level n 0 (f^k) := by
  induction k with
  | zero => simpa using level_one n
  | succ k ih =>
    rw [pow_succ]
    simpa using ih.mul hf

def slices (n : V) (f : LP) := f.coeff.support.image (height n)

theorem mem_slices : j ∈ slices n f ↔ cut n j f ≠ 0 := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    intro he
    apply Finsupp.mem_support_iff.mp hu
    simpa [cut_coeff] using congrArg (fun z : LP => z.coeff u) he
  intro hc
  by_contra h
  apply hc
  apply ext_coeff
  intro u
  by_cases hu : f.coeff u = 0
  · simp [cut_coeff,hu]
  have ht : height n u ≠ j := fun he => h (mem_image.mpr ⟨u,Finsupp.mem_support_iff.mpr hu,he⟩)
  simp [cut_coeff,ht]

theorem reassemble {F : ℤ → LP} {s : Finset ℤ} (h : ∀ j ∈ s, Level n j (F j)) (i : ℤ) :
    cut n i (∑ j ∈ s, F j) = if i ∈ s then F i else 0 := by
  classical
  rw [map_sum]
  have ht (j : ℤ) (hj : j ∈ s) (hne : j ≠ i) : cut n i (F j) = 0 := (h j hj).other hne.symm
  by_cases hi : i ∈ s
  · rw [sum_eq_single_of_mem _ hi ht, (h i hi).cut_eq, ite_eq_left hi]
  rw [ite_eq_right hi]
  exact sum_eq_zero fun j hj => ht j hj (by rintro rfl; contradiction)

theorem split_rows (n : V) (f : LP) : f = ∑ j ∈ slices n f, cut n j f := by
  apply cut_ext n
  intro i
  rw [reassemble (fun j _ => cut_level _ j f)]
  by_cases h : i ∈ slices n f
  · rw [ite_eq_left h]
  rw [ite_eq_right h]
  exact not_ne_iff.mp (mt mem_slices.mpr h)

end MirrorPeriods.Triangles.ZM

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Module.Prod

/-!
# Primitive heights, tangents and two-dimensional lattice identities
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Triangles.ZM

abbrev V := ℤ × ℤ

def height (n u : V) : ℤ := n.1*u.1 + n.2*u.2

def det (n m : V) : ℤ := n.1*m.2 - n.2*m.1

def tan (n : V) : V := (n.2,-n.1)

def Prim (n : V) : Prop := ∃ u, height n u = 1

variable {n m u v : V} {r : ℤ}

@[simp] theorem height_zero (n : V) : height n 0 = 0 := by
  simp [height]

@[simp] theorem zero_height (u : V) : height 0 u = 0 := by
  simp [height]

theorem height_comm (u n : V) : height n u = height u n := by
  simp [height, mul_comm]

@[simp] theorem height_neg (n u : V) : height n (-u) = -height n u := by
  simp [height]
  ring

@[simp] theorem neg_height (n u : V) : height (-n) u = -height n u := by
  rw [height_comm, height_neg, height_comm]

@[simp] theorem height_add (n u v : V) : height n (u+v) = height n u + height n v := by
  simp only [height,Prod.fst_add,Prod.snd_add]
  ring

@[simp] theorem add_height (n m u : V) : height (n+m) u = height n u + height m u := by
  rw [height_comm,height_add,height_comm u n,height_comm u m]

@[simp] theorem height_sub (n u v : V) : height n (u-v) = height n u - height n v := by
  simp [sub_eq_add_neg]

@[simp] theorem sub_height (n m u : V) : height (n-m) u = height n u - height m u := by
  simp [sub_eq_add_neg]

@[simp] theorem height_smul (n u : V) (r : ℤ) : height n (r • u) = r*height n u := by
  simp only [height, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

@[simp] theorem smul_height (n u : V) (r : ℤ) : height (r • n) u = r*height n u := by
  rw [height_comm,height_smul,height_comm]

@[simp] theorem tan_tan (n : V) : tan (tan n) = -n := by
  rfl

@[simp] theorem tan_neg (n : V) : tan (-n) = -tan n := by
  rfl

@[simp] theorem tan_zero : tan 0 = 0 := by
  rfl

@[simp] theorem tan_add (n m : V) : tan (n+m) = tan n + tan m := by
  ext <;> simp [tan,add_comm]

@[simp] theorem tan_smul (n : V) (r : ℤ) : tan (r • n) = r • tan n := by
  ext <;> simp [tan]

@[simp] theorem height_tan (n m : V) : height n (tan m) = det n m := by
  simp [tan,height,det,sub_eq_add_neg]

theorem det_flip (n m : V) : det n m = -det m n := by
  unfold det
  ring

@[simp] theorem det_self (n : V) : det n n = 0 := by
  unfold det
  ring

@[simp] theorem tan_height (n m : V) : height (tan n) m = det m n := by
  rw [height_comm, height_tan]

@[simp] theorem det_tan (n m : V) : det n (tan m) = -height n m := by
  rw [← height_tan,tan_tan,height_neg]

@[simp] theorem tan_det (n m : V) : det (tan n) m = height n m := by
  rw [det_flip,det_tan,neg_neg,height_comm]

@[simp] theorem det_neg (n m : V) : det n (-m) = -det n m := by
  rw [← height_tan,tan_neg,height_neg,height_tan]

@[simp] theorem neg_det (n m : V) : det (-n) m = -det n m := by
  rw [← height_tan,neg_height,height_tan]

@[simp] theorem det_add (n m u : V) : det n (m+u) = det n m + det n u := by
  simp only [← height_tan, tan_add, height_add]

@[simp] theorem add_det (n m u : V) : det (n+m) u = det n u + det m u := by
  simp only [← height_tan, add_height]

@[simp] theorem det_smul (n m : V) (r : ℤ) : det n (r • m) = r * det n m := by
  simp only [← height_tan, tan_smul,height_smul]

@[simp] theorem smul_det (n m : V) (r : ℤ) : det (r • n) m = r * det n m := by
  simp only [← height_tan, smul_height]

theorem Prim.ne (hn : Prim n) : n ≠ 0 := by
  obtain ⟨u,h⟩ := hn
  rintro rfl
  simp at h

theorem Prim.neg (hn : Prim n) : Prim (-n) := by
  obtain ⟨u,h⟩ := hn
  exact ⟨-u, by simp [h]⟩

theorem Prim.tangent (hn : Prim n) : Prim (tan n) := by
  obtain ⟨u,h⟩ := hn
  exact ⟨tan u, by rw [height_tan,tan_det,h]⟩

theorem basis (hu : height n u = 1) (v : V) :
    v = height n v • u + det v u • tan n := by
  unfold height at hu
  ext
  all_goals simp only [height,det,tan, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination -v.1 * hu
  linear_combination -v.2 * hu

theorem Prim.horizontal (hn : Prim n) (h : height n v = 0) : ∃ r : ℤ, v = r • tan n := by
  obtain ⟨u,hu⟩ := hn
  exact ⟨_, by simpa [h] using basis hu v⟩

theorem Prim.parallel (hn : Prim n) (h : det m n = 0) : ∃ r : ℤ, m = r • n := by
  obtain ⟨r,hr⟩ := hn.tangent.horizontal (v := m) (by rwa [tan_height])
  exact ⟨-r,by simpa using hr⟩

theorem Prim.sign (hm : Prim (r • n)) : r = 1 ∨ r = -1 := by
  obtain ⟨u,hu⟩ := hm
  rw [smul_height] at hu
  have hh := congrArg Int.natAbs hu
  rw [Int.natAbs_mul, Int.natAbs_one] at hh
  have hs := Nat.eq_one_of_dvd_one (show r.natAbs ∣ 1 from ⟨_,hh.symm⟩)
  omega

theorem Prim.eq_or_neg (hn : Prim n) (hm : Prim m) (h : det m n = 0) :
    m = n ∨ m = -n := by
  obtain ⟨r,rfl⟩ := hn.parallel h
  rcases hm.sign with rfl|rfl <;> simp

theorem smul_inj (hn : n ≠ 0) {i j : ℤ} (h : i • n = j • n) : i = j := by
  by_contra hi
  apply hn
  ext
  · have he := congrArg Prod.fst h
    simp only [Prod.smul_fst,smul_eq_mul] at he
    exact Classical.byContradiction fun he' => hi (mul_right_cancel₀ he' he)
  have he := congrArg Prod.snd h
  simp only [Prod.smul_snd,smul_eq_mul] at he
  exact Classical.byContradiction fun he' => hi (mul_right_cancel₀ he' he)

theorem primitive_scale (h : n ≠ 0) : ∃ (r : ℤ) (m : V), 0 < r ∧ Prim m ∧ n = r • m := by
  let r : ℤ := n.1.gcd n.2
  have hg : n.1.gcd n.2 ≠ 0 := by
    rw [Ne,Int.gcd_eq_zero_iff]
    exact fun hh => h (Prod.ext hh.1 hh.2)
  have hr : 0 < r := by dsimp [r]; omega
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left n.1 n.2
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right n.1 n.2
  refine ⟨r,(x,y),hr,?_,?_⟩
  · refine ⟨(Int.gcdA n.1 n.2, Int.gcdB n.1 n.2),?_⟩
    apply mul_left_cancel₀ hr.ne'
    dsimp only [height]
    rw [mul_add,← mul_assoc,← mul_assoc,mul_one]
    change r*x*n.1.gcdA n.2 + r*y*n.1.gcdB n.2 = r
    change n.1 = r*x at hx
    change n.2 = r*y at hy
    rw [← hx, ← hy]; exact (Int.gcd_eq_gcd_ab _ _).symm
  exact Prod.ext (by simpa [r] using hx) (by simpa [r] using hy)

end MirrorPeriods.Triangles.ZM

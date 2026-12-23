import MST87.QuintupleBase
import MST87.Section
import MST87.Lattice
namespace MST87.Seven
noncomputable section
open PowerSeries Finset Euler

def hh (j : ℕ) : PS := stretch 168 (by decide) (H 7 j)

lemma cc_H (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 3) : constantCoeff (H 7 j) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_H, sum_eq_single_of_mem (0:ℤ) (mem_Icc.mpr (by omega))]
  · simp [e]
  · intro b hb hne
    have : b = -1 ∨ b = 1 := by have := mem_Icc.mp hb; omega
    rcases this with rfl | rfl <;> norm_num [e] <;> omega
lemma cc_hh (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 3) : constantCoeff (hh j) = 1 := by
  simpa [hh, ← coeff_zero_eq_constantCoeff, coeff_stretch] using cc_H j hj hu

namespace Quint
open Lattice

def x1 (j : ℕ) (x : ℤ) := (42*x+6*j-7).natAbs^2
def x2 (j : ℕ) (x : ℤ) := (42*x+6*j+7).natAbs^2
def x3 (j : ℕ) (x : ℤ) := x1 j 0 + 1176*e 3 1 x
def y0 (j : ℕ) (y : ℤ) := 168*e 7 j y

lemma int_x1 (j : ℕ) (x : ℤ) : (x1 j x : ℤ) = (42*x+6*j-7)^2 := by
  simp [x1, sq_abs]

lemma int_x2 (j : ℕ) (x : ℤ) : (x2 j x : ℤ) = (42*x+6*j+7)^2 := by
  simp [x2, sq_abs]

lemma int_x3 (j : ℕ) (x : ℤ) :
    (x3 j x : ℤ) = (6*j-7)^2 + 588*(3*x*(x-1)+2*x) := by
  rw [x3, Nat.cast_add, int_x1, Nat.cast_mul, e_cast 3 1 x (by decide)]
  have h : (2:ℤ) ∣ (3:ℕ)*x*(x-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Int.even_mul_pred_self x)) _
  linear_combination 588 * Int.mul_ediv_cancel' h

lemma int_y (j : ℕ) (hj : j ≤ 7) (y : ℤ) :
    (y0 j y : ℤ) = 84*(7*y*(y-1)+2*j*y) := by
  rw [y0, Nat.cast_mul, e_cast 7 j y hj]
  have h : (2:ℤ) ∣ (7:ℕ)*y*(y-1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Int.even_mul_pred_self y)) _
  linear_combination 84 * Int.mul_ediv_cancel' h

lemma x1_bound {n j : ℕ} {x : ℤ} (hu : j ≤ 3) (h : x1 j x ≤ n) :
    x ∈ I n := by
  have ha := Nat.le_self_pow (n:=2) (by decide) (42*x+6*j-7).natAbs
  exact mem_Icc.mpr (by unfold x1 at h; omega)

lemma x2_bound {n j : ℕ} {x : ℤ} (hu : j ≤ 3) (h : x2 j x ≤ n) :
    x ∈ I n := by
  have ha := Nat.le_self_pow (n:=2) (by decide) (42*x+6*j+7).natAbs
  exact mem_Icc.mpr (by unfold x2 at h; omega)

lemma eIn {A B n : ℕ} {x : ℤ} (ha : 0<A) (hb : B≤A) (h : e A B x ≤ n) : x ∈ I n := by
  exact mem_Icc.mpr (by have := e_bound A B n x ha hb h; omega)

abbrev ZZ := ℤ × ℤ
def degree (a b : ℤ → ℕ) (p : ZZ) := a p.1 + b p.2
def ps (n : ℕ) (a b : ℤ → ℕ) (r : ℤ) :=
  (I n ×ˢ I n).filter fun p => degree a b p=n ∧ (p.1+p.2)%2=r
def L (n j : ℕ) := ps n (x1 j) (y0 j)
def R (n j : ℕ) := ps n (x2 j) (y0 j)
def T (n j : ℕ) := ps n (x3 j) (y0 (2*j))

lemma ML {j : ℕ} (hu : j ≤ 3) (n : ℕ) (r : ℤ) (p : ZZ) :
    p ∈ L n j r ↔ degree (x1 j) (y0 j) p=n ∧ (p.1+p.2)%2=r :=
  mem_filter.trans ⟨And.right, fun h => ⟨mem_product.mpr
    ⟨x1_bound hu (by unfold degree at h; omega),
     eIn (A:=7) (B:=j) (by decide) (by omega) (by unfold degree y0 at h; omega)⟩, h⟩⟩

lemma MR {j : ℕ} (hu : j ≤ 3) (n : ℕ) (r : ℤ) (p : ZZ) :
    p ∈ R n j r ↔ degree (x2 j) (y0 j) p=n ∧ (p.1+p.2)%2=r :=
  mem_filter.trans ⟨And.right, fun h => ⟨mem_product.mpr
    ⟨x2_bound hu (by unfold degree at h; omega),
     eIn (A:=7) (B:=j) (by decide) (by omega) (by unfold degree y0 at h; omega)⟩, h⟩⟩

lemma MT {j : ℕ} (hu : j ≤ 3) (n : ℕ) (r : ℤ) (p : ZZ) :
    p ∈ T n j r ↔ degree (x3 j) (y0 (2*j)) p=n ∧ (p.1+p.2)%2=r :=
  mem_filter.trans ⟨And.right, fun h => ⟨mem_product.mpr
    ⟨eIn (A:=3) (B:=1) (by decide) (by decide) (by unfold degree x3 at h; omega),
     eIn (A:=7) (B:=2*j) (by decide) (by omega) (by unfold degree y0 at h; omega)⟩, h⟩⟩

lemma norm1 (j : ℕ) (hj : j ≤ 3) (x y u v : ℤ)
    (hu : 2*u=y-x) (hv : 2*v=3*x+y) :
    degree (x1 j) (y0 j) (x,y) = degree (x3 j) (y0 (2*j)) (u,v) := by
  apply Int.ofNat_inj.mp
  simp only [degree,Nat.cast_add,int_x1,int_x3,int_y j (by omega),int_y (2*j) (by omega), Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -(441*(2*u+y-x)-294)*hu - (147*(2*v+3*x+y)-294+168*j)*hv

lemma norm2 (j : ℕ) (hj : j ≤ 3) (x y u v : ℤ)
    (hu : 2*u=x-y+1) (hv : 2*v=3*x+y+1) :
    degree (x2 j) (y0 j) (x,y) = degree (x3 j) (y0 (2*j)) (u,v) := by
  apply Int.ofNat_inj.mp
  simp only [degree,Nat.cast_add,int_x2,int_x3,int_y j (by omega),int_y (2*j) (by omega), Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -(441*(2*u+x-y+1)-294)*hu - (147*(2*v+3*x+y+1)-294+168*j)*hv

lemma norm3 (j : ℕ) (hj : j ≤ 3) (x y u v : ℤ)
    (hu : 2*u=x+y-1) (hv : 2*v=3*x-y+1) :
    degree (x1 j) (y0 j) (x,y) = degree (x2 j) (y0 j) (u,v) := by
  apply Int.ofNat_inj.mp
  simp only [degree,Nat.cast_add,int_x1,int_x2,int_y j (by omega)]
  linear_combination -(441*(2*u+x+y-1)+252*j+294)*hu - (147*(2*v+3*x-y+1)-294+84*j)*hv

def p1 (p : ZZ) : ZZ := ((p.2-p.1)/2,(3*p.1+p.2)/2)
def i1 (p : ZZ) : ZZ := ((p.2-p.1)/2,(p.2+3*p.1)/2)
def p2 (p : ZZ) : ZZ := ((p.1-p.2+1)/2,(3*p.1+p.2+1)/2)
def i2 (p : ZZ) : ZZ := ((p.2+p.1-1)/2,(p.2-3*p.1+1)/2)
def p3 (p : ZZ) : ZZ := ((p.1+p.2-1)/2,(3*p.1-p.2+1)/2)
def i3 (p : ZZ) : ZZ := ((p.1+p.2)/2,(3*p.1-p.2+2)/2)

lemma cnt1 {j : ℕ} (hu : j ≤ 3) (n : ℕ) : #(L n j 0) = #(T n j 0) := by
  refine card_nbij' p1 i1 ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, ML hu, MT hu, p1] at he ⊢
    exact ⟨(norm1 j hu a b ((b-a)/2) ((3*a+b)/2) (by omega) (by omega)).symm.trans he.1,by omega⟩
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, ML hu, MT hu, i1] at he ⊢
    exact ⟨(norm1 j hu ((b-a)/2) ((b+3*a)/2) a b (by omega) (by omega)).trans he.1,by omega⟩
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, ML hu, p1, i1, Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, MT hu, p1, i1, Prod.mk.injEq] at he ⊢
    omega

lemma cnt2 {j : ℕ} (hu : j ≤ 3) (n : ℕ) : #(R n j 1) = #(T n j 1) := by
  refine card_nbij' p2 i2 ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, MR hu, MT hu, p2] at he ⊢
    exact ⟨(norm2 j hu a b ((a-b+1)/2) ((3*a+b+1)/2) (by omega) (by omega)).symm.trans he.1,by omega⟩
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, MR hu, MT hu, i2] at he ⊢
    exact ⟨(norm2 j hu ((b+a-1)/2) ((b-3*a+1)/2) a b (by omega) (by omega)).trans he.1,by omega⟩
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, MR hu, p2, i2, Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, MT hu, p2, i2, Prod.mk.injEq] at he ⊢
    omega

lemma cnt3 {j : ℕ} (hu : j ≤ 3) (n : ℕ) : #(L n j 1) = #(R n j 0) := by
  refine card_nbij' p3 i3 ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, ML hu, MR hu, p3] at he ⊢
    exact ⟨(norm3 j hu a b ((a+b-1)/2) ((3*a-b+1)/2) (by omega) (by omega)).symm.trans he.1,by omega⟩
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, ML hu, MR hu, i3] at he ⊢
    exact ⟨(norm3 j hu ((a+b)/2) ((3*a-b+2)/2) a b (by omega) (by omega)).trans he.1,by omega⟩
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, ML hu, p3, i3, Prod.mk.injEq] at he ⊢
    omega
  · rintro ⟨a,b⟩ he
    simp only [mem_coe, MR hu, p3, i3, Prod.mk.injEq] at he ⊢
    omega


end Quint
end
end MST87.Seven

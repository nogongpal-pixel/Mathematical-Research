import MST87.EulerCoeff
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
/-!
Three lattice classes of x²+3y². Signed counts cancel in pairs under
a rotation by 60 degrees. Each inverse uses only division by 2 on the
specified parity class. This file has no analytic input.
-/
namespace MST87.Mixed
open PowerSeries Finset MST87.Euler
noncomputable section

def idx (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)-1) (n+1)
def pairs (A B d n : ℕ) (r : ℤ) :=
  (idx n ×ˢ idx n).filter fun p =>
    d + e 7 A p.1 + e 21 B p.2 = n ∧ (p.1+p.2)%2=r

lemma inside (A B d n : ℕ) (ha : A ≤ 7) (hb : B ≤ 21) (p : ℤ × ℤ)
    (h : d+e 7 A p.1+e 21 B p.2=n) :
    p ∈ idx n ×ˢ idx n := by
  rw [mem_product,idx,mem_Icc,mem_Icc]
  exact ⟨e_bound 7 A _ _ (by decide) ha (by omega),e_bound 21 B _ _ (by decide) hb (by omega)⟩

lemma weights (A B d n : ℕ) (h : A ≤ 7) (k : B ≤ 21) (r : ℤ) (p : ℤ × ℤ) :
    p ∈ pairs A B d n r ↔ d + e 7 A p.1 + e 21 B p.2 = n ∧ (p.1+p.2)%2 = r := by
  rw [pairs,mem_filter]
  exact ⟨And.right, fun hp => ⟨inside A B d n h k p hp.1,hp⟩⟩

def a (n : ℕ) (r : ℤ) := pairs 1 9 0 n r
def b (n : ℕ) (r : ℤ) := pairs 3 6 0 n r
def c (n : ℕ) (r : ℤ) := pairs 2 3 1 n r

theorem norm (A B : ℕ) (x y : ℤ) (ha : A ≤ 7) (hb : B ≤ 21) :
    2*((e 7 A x:ℤ)+e 21 B y) =
      (7*x*(x-1)+2*A*x) + (21*y*(y-1)+2*B*y) := by
  rw [e_cast _ _ _ ha,e_cast _ _ _ hb]
  have dbl (A z : ℤ) : 2*(A*z*(z-1)/2) = A*z*(z-1) := by
    apply Int.mul_ediv_cancel'
    have h : 2 ∣ z ∨ 2 ∣ z-1 := by omega
    exact h.elim (fun hz => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz _) _)
      (fun hz => dvd_mul_of_dvd_right hz _)
  rw [mul_add, mul_add (2:ℤ) (_ / _), mul_add (2:ℤ) (_ / _), dbl,dbl]
  push_cast
  ring

private lemma norm_ab (x y u v : ℤ)
    (hu : 2*u=x-3*y) (hv : 2*v=x+y) :
    0+e 7 1 x+e 21 9 y = 0+e 7 3 u+e 21 6 v := by
  have ha := norm 1 9 x y (by decide) (by decide)
  have hb := norm 3 6 u v (by decide) (by decide)
  have eq : 4*((0*2+2*((e 7 1 x:ℤ)+e 21 9 y)) -
             (0*2+2*((e 7 3 u:ℤ)+e 21 6 v))) = 0 := by
    rw [ha,hb]
    push_cast
    linear_combination -(7*(2*u+(x-3*y)) + (-2))*hu -
        (21*(2*v+(x+y)) + (-18))*hv
  omega

lemma card_ab (n : ℕ) : #(a n 0) = #(b n 0) := by
  refine card_bij' (fun p _ => ((p.1-3*p.2)/2,(p.1+p.2)/2))
    (fun p _ => ((p.1+3*p.2)/2,(p.2-p.1)/2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    simp only [a,b,weights 1 9 _ _ (by decide) (by decide),weights 3 6 _ _ (by decide) (by decide)] at hp ⊢
    exact ⟨(norm_ab x y _ _ (by omega) (by omega)).symm.trans hp.1,by omega⟩
  · rintro ⟨u,v⟩ hp
    simp only [a,b,weights 1 9 _ _ (by decide) (by decide),weights 3 6 _ _ (by decide) (by decide)] at hp ⊢
    exact ⟨(norm_ab _ _ u v (by omega) (by omega)).trans hp.1,by omega⟩
  · rintro ⟨x,y⟩ hp
    simp only [a,weights 1 9 _ _ (by decide) (by decide),Prod.mk.injEq] at hp ⊢
    constructor <;> omega
  · rintro ⟨u,v⟩ hp
    simp only [b,weights 3 6 _ _ (by decide) (by decide),Prod.mk.injEq] at hp ⊢
    constructor <;> omega


private lemma norm_bc (x y u v : ℤ)
    (hu : 2*u=x-3*y+1) (hv : 2*v=1-x-y) :
    0+e 7 3 x+e 21 6 y = 1+e 7 2 u+e 21 3 v := by
  have ha := norm 3 6 x y (by decide) (by decide)
  have hb := norm 2 3 u v (by decide) (by decide)
  have eq : 4*((0*2+2*((e 7 3 x:ℤ)+e 21 6 y)) -
             (1*2+2*((e 7 2 u:ℤ)+e 21 3 v))) = 0 := by
    rw [ha,hb]
    push_cast
    linear_combination -(7*(2*u+(x-3*y+1)) + (-6))*hu -
        (21*(2*v+(1-x-y)) + (-30))*hv
  omega

lemma card_bc (n : ℕ) : #(b n 1) = #(c n 1) := by
  refine card_bij' (fun p _ => ((p.1-3*p.2+1)/2,(1-p.1-p.2)/2))
    (fun p _ => ((1+p.1-3*p.2)/2,(1-p.1-p.2)/2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    simp only [b,c,weights 3 6 _ _ (by decide) (by decide),weights 2 3 _ _ (by decide) (by decide)] at hp ⊢
    exact ⟨(norm_bc x y _ _ (by omega) (by omega)).symm.trans hp.1,by omega⟩
  · rintro ⟨u,v⟩ hp
    simp only [b,c,weights 3 6 _ _ (by decide) (by decide),weights 2 3 _ _ (by decide) (by decide)] at hp ⊢
    exact ⟨(norm_bc _ _ u v (by omega) (by omega)).trans hp.1,by omega⟩
  · rintro ⟨x,y⟩ hp
    simp only [b,weights 3 6 _ _ (by decide) (by decide),Prod.mk.injEq] at hp ⊢
    constructor <;> omega
  · rintro ⟨u,v⟩ hp
    simp only [c,weights 2 3 _ _ (by decide) (by decide),Prod.mk.injEq] at hp ⊢
    constructor <;> omega


private lemma norm_ca (x y u v : ℤ)
    (hu : 2*u=2-x-3*y) (hv : 2*v=y-x) :
    1+e 7 2 x+e 21 3 y = 0+e 7 1 u+e 21 9 v := by
  have ha := norm 2 3 x y (by decide) (by decide)
  have hb := norm 1 9 u v (by decide) (by decide)
  have eq : 4*((1*2+2*((e 7 2 x:ℤ)+e 21 3 y)) -
             (0*2+2*((e 7 1 u:ℤ)+e 21 9 v))) = 0 := by
    rw [ha,hb]
    push_cast
    linear_combination -(7*(2*u+(2-x-3*y)) + (-10))*hu -
        (21*(2*v+(y-x)) + (-6))*hv
  omega

lemma card_ca (n : ℕ) : #(c n 0) = #(a n 1) := by
  refine card_bij' (fun p _ => ((2-p.1-3*p.2)/2,(p.2-p.1)/2))
    (fun p _ => ((1-p.1-3*p.2)/2,(1-p.1+p.2)/2)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    simp only [c,a,weights 2 3 _ _ (by decide) (by decide),weights 1 9 _ _ (by decide) (by decide)] at hp ⊢
    exact ⟨(norm_ca x y _ _ (by omega) (by omega)).symm.trans hp.1,by omega⟩
  · rintro ⟨u,v⟩ hp
    simp only [c,a,weights 2 3 _ _ (by decide) (by decide),weights 1 9 _ _ (by decide) (by decide)] at hp ⊢
    exact ⟨(norm_ca _ _ u v (by omega) (by omega)).trans hp.1,by omega⟩
  · rintro ⟨x,y⟩ hp
    simp only [c,weights 2 3 _ _ (by decide) (by decide),Prod.mk.injEq] at hp ⊢
    constructor <;> omega
  · rintro ⟨u,v⟩ hp
    simp only [a,weights 1 9 _ _ (by decide) (by decide),Prod.mk.injEq] at hp ⊢
    constructor <;> omega

end
end MST87.Mixed

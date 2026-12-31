module

public import MirrorPeriods.TrianglesExtra.Duality
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Int.LeastGreatest

/-!
# Lattice points cut out by all supporting half-planes
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

def Inside (f : LP) (u : V) : Prop := ∀ m : V, Prim m → H m f ≤ height m u

open scoped Classical in
def poly (f : LP) := ((Icc (H ex f) (-H (-ex) f)) ×ˢ
    Icc (H ey f) (-H (-ey) f)).filter (Inside f)

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem Inside.bounds (hu : Inside f u) (hn : Prim n) :
    H n f ≤ height n u ∧ height n u ≤ -H (-n) f := by
  refine ⟨hu n hn,?_⟩
  have h := hu _ hn.neg
  rw [neg_height] at h
  omega

@[simp] theorem mem_poly : u ∈ poly f ↔ Inside f u := by
  classical
  rw [poly,mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  simpa only [mem_product,mem_Icc,ex_height,ey_height] using And.intro (h.bounds prim_ex) (h.bounds prim_ey)

theorem inside_of_mem (hu : u ∈ f.coeff.support) : Inside f u := by
  exact fun m _ => H_le m hu

theorem low_inside : (∀ n, Prim n → low n (H n f) g) ↔ g.coeff.support ⊆ poly f := by
  simp only [low_support,Finset.subset_iff,mem_poly,Inside]
  exact ⟨fun h _ hu m hm => h m hm _ hu, fun h m hm _ hu => h hu m hm⟩

theorem poly_translation (u : V) (hf : f ≠ 0) : (poly (mon u*f)).card = (poly f).card := by
  symm
  apply Finset.card_equiv (Equiv.addLeft u)
  intro v
  rw [mem_poly,mem_poly]
  change Inside f v ↔ Inside (mon u*f) (u+v)
  simp [Inside,H_translation _ _ hf]

theorem inside_change (e : V ≃+ V) (f : LP) (u : V) :
    Inside f u ↔ Inside (change e f) (e u) := by
  constructor
  · intro h m hm
    have he := h _ (hm.lift e.symm)
    rw [lift_height,AddEquiv.symm_symm] at he
    have hh := change_H e (liftNormal e.symm m) f
    simpa [← hh] using he
  intro h m hm
  simpa only [lift_pair,change_H] using h _ (hm.lift e)

theorem poly_change (e : V ≃+ V) (f : LP) : (poly (change e f)).card = (poly f).card := by
  symm
  apply Finset.card_equiv e.toEquiv
  intro u
  rw [mem_poly,mem_poly]
  exact inside_change _ _ _

theorem Move.bent_H (h : Move n c p f g) (hn : Prim n) (hm : Prim m) (hf : f ≠ 0) :
    H (bend n p m) g = c * min (det m n) 0 + H m f := by
  by_cases hd : det m n = 0
  · rw [bend,ite_eq_right (by omega),hd,min_self,mul_zero,zero_add]
    rcases hn.eq_or_neg hm hd with rfl|rfl
    · exact h.height_eq.symm
    exact h.top_eq.symm
  exact h.fan_height hf hd

def Lower (n : V) (f : LP) (u : V) (i : ℤ) :=
  ∀ m, Prim m → 0 ≤ det m n → H m f ≤ height m u + i * det m n

def Upper (n : V) (f : LP) (u : V) (i : ℤ) :=
  ∀ m, Prim m → det m n ≤ 0 → H m f ≤ height m u + i * det m n

theorem inside_line : Inside f (u + i • tan n) ↔ Lower n f u i ∧ Upper n f u i := by
  simp only [Inside,height_add,height_smul,height_tan,Lower,Upper]
  constructor
  · exact fun h => ⟨fun m hm _ => h m hm,fun m hm _ => h m hm⟩
  rintro ⟨h,k⟩ m hm
  exact (le_total 0 (det m n)).elim (h _ hm) (k _ hm)

theorem Lower.mono (h : Lower n f u i) (hij : i ≤ j) : Lower n f u j := by
  intro m hm hd
  exact (h m hm hd).trans (by gcongr)

theorem Upper.mono (h : Upper n f u i) (hij : j ≤ i) : Upper n f u j := by
  intro m hm hd
  exact (h m hm hd).trans (add_le_add_right (mul_le_mul_of_nonpos_right hij hd) _)

theorem Move.lower (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0) :
    Lower n g u i ↔ Lower n f u i := by
  constructor
  · intro l m hm hd
    have hh := l _ (hm.bend n p) (by rwa [bend_det])
    rw [h.bent_H hn hm hf,bend_det,bend,ite_eq_right (by omega),min_eq_right hd] at hh
    simpa using hh
  intro l m hm hd
  let k := bend n (-p) m
  have hk : Prim k := hm.bend n (-p)
  have hk' : det k n = det m n := bend_det _ _ _
  have he := h.bent_H hn hk hf
  rw [show bend n p k = m from (fan n p).apply_symm_apply m,hk',min_eq_right hd] at he
  have hkm : k = m := by simp [k,bend,not_lt.mpr hd]
  simpa [he,hkm] using l m hm hd

theorem Move.upper_ineq (h : Move n c p f g) (hn : Prim n) (hm : Prim m) (hf : f ≠ 0)
    (hd : det m n ≤ 0) : H (bend n p m) g ≤ height (bend n p m) u + i * det (bend n p m) n ↔
      H m f ≤ height m u + (i - (c + p*height n u)) * det m n := by
  rw [h.bent_H hn hm hf,bend_det,bend_formula,add_height,smul_height,
    det_flip n m,max_eq_left (by omega),min_eq_left hd]
  rw [add_comm (c * det m n),← le_sub_iff_add_le]
  ring_nf

theorem Move.upper (h : Move n c p f g) (hn : Prim n) (hf : f ≠ 0) :
    Upper n g u i ↔ Upper n f u (i - (c + p*height n u)) := by
  constructor
  · intro l m hm hd
    apply (h.upper_ineq hn hm hf hd).mp
    exact l _ (hm.bend n p) (by rwa [bend_det])
  intro l m hm hd
  have hl := (h.upper_ineq hn (hm.bend n (-p)) hf (by rwa [bend_det])).mpr
    (l _ (hm.bend n (-p)) (by rwa [bend_det]))
  rwa [show bend n p (bend n (-p) m) = m from (fan n p).apply_symm_apply m] at hl

end MirrorPeriods.Triangles.ZM

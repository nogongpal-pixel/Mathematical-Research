/-
Model ID: GPT-6 (exact ID unavailable)
The five polynomial representations over any characteristic-zero field.
-/
import Affine
import Mathlib.Tactic.FinCases

noncomputable section
namespace BKN.Five.Highest
open Matrix

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

abbrev Two (R : Type*) := Matrix (Fin 2) (Fin 2) R
abbrev Special (R : Type*) [CommRing R] := SpecialLinearGroup (Fin 2) R
abbrev ProductGroup (R : Type*) [CommRing R] := Rˣ × Special R × Special R

inductive Power where
  | trivial
  | standard
  | square
  deriving DecidableEq

def deg : Power → ℕ
  | .trivial => 0
  | .standard => 1
  | .square => 2

abbrev Axis (a : Power) := Fin (deg a + 1)

variable {R : Type*} [CommRing R]

def square (A : Two R) : Matrix (Fin 3) (Fin 3) R :=
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  !![a^2, 2*a*b, b^2; a*c, a*d+b*c, b*d; c^2, 2*c*d, d^2]

def power : (s : Power) → Two R → Matrix (Axis s) (Axis s) R
  | .trivial, _ => 1
  | .standard, A => A
  | .square, A => square A


section Isolation

variable {K I Γ : Type*} [Field K] [Fintype I] [DecidableEq I]

def Stable (A : Γ → Matrix I I K) (V : Submodule K (I → K)) : Prop :=
  ∀ g v, v ∈ V → A g *ᵥ v ∈ V

def Simple (A : Γ → Matrix I I K) : Prop :=
  ∀ V, Stable A V → V = ⊥ ∨ V = ⊤

def Separates (A : Γ → Matrix I I K) : Prop :=
  ∀ i j, i ≠ j → ∃ g d, A g = Matrix.diagonal d ∧ d i ≠ d j

variable {A : Γ → Matrix I I K} {V : Submodule K (I → K)}

lemma isolate (hs : Stable A V) (hd : Separates A)
    {v : I → K} (hv : v ∈ V) {i : I} (hi : v i ≠ 0) (s : Finset I) :
    ∃ w ∈ V, w i ≠ 0 ∧ ∀ j ∈ s, i ≠ j → w j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,hv,hi,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨w,hw,hwi,hws⟩ := ih
    by_cases he : i = j
    · exact ⟨w,hw,hwi,by simpa [← he] using hws⟩
    obtain ⟨g,d,hg,hij⟩ := hd i j he
    refine ⟨A g *ᵥ w - d j • w, V.sub_mem (hs g w hw) (V.smul_mem _ hw),?_,?_⟩
    all_goals simp only [hg, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul]
    · exact mul_ne_zero (sub_ne_zero.mpr hij) hwi
    intro k hk hik
    rcases Finset.mem_insert.mp hk with rfl|hk
    · simp
    rw [hws k hk hik, mul_zero]

lemma basis_mem (hs : Stable A V) (hd : Separates A)
    {v : I → K} (hv : v ∈ V) {i : I} (hi : v i ≠ 0) : Pi.single i (1:K) ∈ V := by
  obtain ⟨w,hw,hwi,hws⟩ := isolate hs hd hv hi Finset.univ
  convert V.smul_mem (w i)⁻¹ hw using 1
  funext j
  by_cases h : i = j
  · subst j; simp [hwi]
  simp [Ne.symm h,hws j (Finset.mem_univ _) h]

theorem simple_of_mixing (hd : Separates A)
    (g : Γ) (hm : ∀ i j, A g i j ≠ 0) : Simple A := by
  intro W hs
  by_cases hz : W = ⊥
  · exact .inl hz
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  have hu := hs g _ (basis_mem hs hd hv hi)
  have hb (j : I) := basis_mem hs hd hu (i:=j) (by simpa [mulVec_single] using hm j i)
  right
  rw [eq_top_iff]
  intro x _
  convert W.sum_mem (t:=Finset.univ) (fun j _ => W.smul_mem (x j) (hb j)) using 1
  funext k
  simp [Finset.sum_apply,Pi.single_apply]

end Isolation

lemma square_mul (A B : Two R) : square (A * B) = square A * square B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [square, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

lemma square_one : square (1 : Two R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [square]

lemma power_mul (a : Power) (A B : Two R) : power a (A * B) = power a A * power a B := by
  cases a
  · simp [power]
  · rfl
  · exact square_mul _ _

lemma power_one (a : Power) : power a (1 : Two R) = 1 := by
  cases a
  · rfl
  · rfl
  · exact square_one

structure Shape where
  k : ℕ
  left : Power
  right : Power
  deriving DecidableEq

abbrev Slot (s : Shape) := Axis s.left × Axis s.right

def entries (s : Shape) (z : R) (A B : Two R) : Matrix (Slot s) (Slot s) R :=
  Matrix.of fun i j => z^s.k * power s.left A i.1 j.1 * power s.right B i.2 j.2

lemma entries_mul (s : Shape) (z w : R) (A B A' B' : Two R) :
    entries s (z*w) (A*A') (B*B') = entries s z A B * entries s w A' B' := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [entries, of_apply, mul_pow, power_mul, Matrix.mul_apply]
  rw [Finset.mul_sum _ _ (z ^ s.k * w ^ s.k), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ac_rfl

lemma entries_one (s : Shape) : entries s (1:R) 1 1 = 1 := by
  ext ⟨i,j⟩ ⟨l,m⟩
  simp [entries, power_one, one_apply, Prod.mk.injEq, ← ite_and, and_comm]

def rep (s : Shape) : ProductGroup R →* Matrix (Slot s) (Slot s) R where
  toFun g := entries s g.1 g.2.1 g.2.2
  map_one' := entries_one s
  map_mul' _ _ := entries_mul s _ _ _ _ _ _

def step (x : R) : Special R :=
  ⟨!![1,x;0,1], by simp [Matrix.det_fin_two_of]⟩

def mix : Special R :=
  ⟨!![1,1;1,2], by simp [Matrix.det_fin_two_of,show (2:R) - 1 = 1 by ring]⟩

def scaling (x : Rˣ) : Special R :=
  ⟨!![(x:R),0;0,↑x⁻¹], by simp [Matrix.det_fin_two_of]⟩

def axis (a : Power) (x : Rˣ) (i : Axis a) :=
  (x:R)^(deg a-i.val) * (x⁻¹:Rˣ).val^i.val

def wt (s : Shape) (z x y : Rˣ) (i : Slot s) :=
  (z:R)^s.k * axis s.left x i.1 * axis s.right y i.2

lemma torus_axis (a : Power) (x : Rˣ) (i j : Axis a) :
    power a (scaling x) i j = if i = j then axis a x i else 0 := by
  cases a
  all_goals fin_cases i <;> fin_cases j <;>
    simp [power, square, axis, scaling, deg]

theorem torus (s : Shape) (z x y : Rˣ) :
    rep s (z,scaling x,scaling y) = Matrix.diagonal (wt s z x y) := by
  ext ⟨i,j⟩ ⟨l,m⟩
  change (z:R)^s.k * power s.left (scaling x) i l * power s.right (scaling y) j m = _
  simp [torus_axis, diagonal_apply, wt, ← ite_and, and_comm]

lemma upper_axis (a : Power) (t : R) (i : Axis a) :
    power a (step t) i 0 = if i = 0 then (1:R) else 0 := by
  cases a
  all_goals fin_cases i <;> simp [power, square, step, Matrix.one_apply]

abbrev peak (s : Shape) : Slot s := (0,0)
def vector (s : Shape) : Slot s → R := Pi.single (peak s) 1

theorem fixed (s : Shape) (x y : R) :
    rep s (1,step x,step y) *ᵥ vector s = vector s (R:=R) := by
  rw [vector, mulVec_single, MulOpposite.op_one, one_smul]
  funext ⟨i,j⟩
  change (↑(1:Rˣ):R)^s.k * power s.left (step x) i 0 * power s.right (step y) j 0 = _
  simp [upper_axis, Pi.single_apply, peak, ← ite_and, and_comm]

theorem highest (s : Shape) (z x y : Rˣ) :
    rep s (z,scaling x,scaling y) *ᵥ vector s =
      ((z:R)^s.k * (x:R)^deg s.left * (y:R)^deg s.right) • vector s := by
  funext i
  rw [torus,Matrix.mulVec_diagonal]
  by_cases h : i = peak s
  · simp [h,wt,axis,peak]
  simp [vector,h]

variable {K : Type*} [Field K] [CharZero K]

def two : Kˣ := Units.mk0 2 (by norm_num)

lemma sep_axis (a : Power) : Function.Injective (axis a (two : Kˣ)) := by
  intro i j h
  cases a <;> fin_cases i <;> fin_cases j <;> norm_num [axis,two,deg] at h
  all_goals rfl

lemma axis_one (a : Power) (i : Axis a) : axis a (1:Rˣ) i = 1 := by simp [axis]

lemma separate (s : Shape) : Separates (rep s (R:=K)) := by
  intro i j hij
  by_cases h : i.1 = j.1
  · refine ⟨(1,scaling 1,scaling two),_,torus _ _ _ _,?_⟩
    simp only [wt,axis_one,Units.val_one,one_pow,one_mul]
    exact mt (fun e => Prod.ext h (sep_axis _ e)) hij
  refine ⟨(1,scaling two,scaling 1),_,torus _ _ _ _,?_⟩
  simp only [wt,axis_one,Units.val_one,one_pow,one_mul,mul_one]
  exact fun e => h (sep_axis _ e)

lemma mix_axis (a : Power) (i j : Axis a) :
    power a (mix : Special K) i j ≠ (0:K) := by
  cases a
  all_goals fin_cases i <;> fin_cases j <;> norm_num [mix,power,square]

theorem simple (s : Shape) : Simple (rep s (R:=K)) := by
  apply simple_of_mixing (separate s) (1,mix,mix)
  intro i j
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (mix_axis _ _ _)) (mix_axis _ _ _)

def shape : Fin 5 → Shape
  | 0 => ⟨1,.trivial,.trivial⟩
  | 1 => ⟨1,.standard,.trivial⟩
  | 2 => ⟨2,.trivial,.standard⟩
  | 3 => ⟨2,.standard,.standard⟩
  | 4 => ⟨2,.square,.standard⟩

def weight (i : Fin 5) : ℕ × ℕ × ℕ :=
  ((shape i).k, deg (shape i).left, deg (shape i).right)

def total (w : List (Fin 5)) := (w.map weight).sum

lemma append (w : List (Fin 5)) (i) : total (w++[i]) = total w + weight i := by
  simp [total]

theorem word (k l m : ℕ) (h : Bounds.Generated k l m) :
    ∃ w, total w = (k,l,m) := by
  induction h with
  | origin => exact ⟨[],rfl⟩
  | @one k l m i _ h ih =>
    obtain ⟨w,hw⟩ := ih
    obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
    · exact ⟨_,(append w 0).trans (congrArg (· + weight 0) hw)⟩
    · exact ⟨_,(append w 1).trans (congrArg (· + weight 1) hw)⟩
  | @two k l m i _ h ih =>
    obtain ⟨w,hw⟩ := ih
    obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · exact ⟨_,(append w 2).trans (congrArg (· + weight 2) hw)⟩
    · exact ⟨_,(append w 3).trans (congrArg (· + weight 3) hw)⟩
    · exact ⟨_,(append w 4).trans (congrArg (· + weight 4) hw)⟩

def Dominant (d : ℕ × ℕ × ℕ) := d.2.1 ≤ d.1 ∧ 2*d.2.2 ≤ d.1

lemma generators : ∀ i, Dominant (weight i) := by
  unfold Dominant
  decide

lemma total_dual (w : List (Fin 5)) : Dominant (total w) := by
  induction w with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons i w ih =>
    have h := generators i
    change Dominant (weight i + total w)
    exact ⟨add_le_add h.1 ih.1, (Nat.mul_add 2 _ _).le.trans (add_le_add h.2 ih.2)⟩

theorem dual_word (k l m : ℕ) : HY.Dual k l m ↔ ∃ w, total w = (k,l,m) := by
  rw [HY.dual_iff]
  refine ⟨word _ _ _,?_⟩
  rintro ⟨w, hw⟩
  exact (Bounds.dual _ _ _).mpr (show Dominant (k,l,m) from hw ▸ total_dual w)

def signedDual (k l m : ℤ) : Prop :=
  (∀ a ∈ evenWeights 1, 0 ≤ k + l*a) ∧
  (∀ b ∈ evenWeights 2, 0 ≤ k + m*b)

theorem signed_word (k l m : ℤ) : signedDual k l m ↔
    ∃ w, k = (total w).1 ∧ (l = (total w).2.1 ∨ l = -((total w).2.1:ℤ)) ∧
      (m = (total w).2.2 ∨ m = -((total w).2.2:ℤ)) := by
  have e : evenWeights 1 = [1,0,-1] := by decide
  have f : evenWeights 2 = [2,1,0,-1,-2] := by decide
  simp only [signedDual,e,f,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    have l1 := h.1 (-1) (by simp)
    have l2 := h.1 1 (by simp)
    have m1 := h.2 (-2) (by simp)
    have m2 := h.2 2 (by simp)
    obtain ⟨w,hw⟩ := word k.toNat l.natAbs m.natAbs ((Bounds.dual _ _ _).mpr (by omega))
    refine ⟨w,?_⟩
    simp only [hw]
    omega
  rintro ⟨w,hk,hl,hm⟩
  have H := total_dual w
  unfold Dominant at H
  constructor
  · rintro a (rfl|rfl|rfl) <;> omega
  rintro a (rfl|rfl|rfl|rfl|rfl) <;> omega

/-- Irreducibility on all points together with a nonzero highest
vector for the chosen upper triangular Borel. The full action on
each monomial weight space is given in torus. -/
def Realizes (K : Type*) [Field K] (s : Shape) : Prop :=
  Simple (rep s (R:=K)) ∧ (vector s : Slot s → K) ≠ 0 ∧
  (∀ x y : K, rep s (1,step x,step y) *ᵥ vector s = (vector s : Slot s → K)) ∧
  (∀ z x y : Kˣ, rep s (z,scaling x,scaling y) *ᵥ vector s =
    ((z:K)^s.k * (x:K)^deg s.left * (y:K)^deg s.right) • vector s)

theorem realizes (i : Fin 5) : Realizes K (shape i) := by
  refine ⟨simple _,?_,fixed _,highest _⟩
  intro h
  simpa [vector] using congrFun h (peak (shape i))

end BKN.Five.Highest
#print axioms BKN.Five.Highest.entries_mul
#print axioms BKN.Five.Highest.torus
#print axioms BKN.Five.Highest.simple
#print axioms BKN.Five.Highest.realizes
#print axioms BKN.Five.Highest.dual_word
#print axioms BKN.Five.Highest.signed_word

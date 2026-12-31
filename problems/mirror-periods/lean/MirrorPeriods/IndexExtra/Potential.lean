module

public import MirrorPeriods.IndexExtra.Ambient

/-!
# The explicit loop polynomial and weighted homogeneity
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

def exponentAt (i : Position n) := (beta i).toNat

noncomputable def termAt (x : Ambient n) : Coord n → ℂ
  | .inl s => x (.inl s) ^ 2
  | .inr i => x (.inr i) ^ exponentAt i * x (.inr (arrowTarget i))

noncomputable def potential (x : Ambient n) : ℂ := ∑ j, termAt x j

def scalarAt (f : Coord n → ℂˣ) : Coord n → ℂˣ
  | .inl s => f (.inl s) ^ 2
  | .inr i => f (.inr i) ^ beta i * f (.inr (arrowTarget i))

def Homogeneous (f : Coord n → ℂˣ) (c : ℂˣ) := ∀ j, scalarAt f j = c

theorem exponent_large (i : Position n) : 2 ≤ exponentAt i := by
  have := beta_large i
  unfold exponentAt; omega

theorem exponent_int (i : Position n) : (exponentAt i:ℤ) = beta i :=
  Int.toNat_of_nonneg (le_trans (by decide) (beta_large i))

theorem scalar_body (f : Coord n → ℂˣ) (i : Position n) :
    (scalarAt f (.inr i) : ℂ) =
      (f (.inr i) : ℂ)^exponentAt i * (f (.inr (arrowTarget i)) : ℂ) := by
  rw [scalarAt,← exponent_int i,zpow_natCast]
  simp

theorem term_translate (f : Coord n → ℂˣ) (x : Ambient n) (j : Coord n) :
    termAt (translate f x) j = (scalarAt f j:ℂ) * termAt x j := by
  cases j with
  | inl s => simp [termAt,translate,scalarAt,mul_pow]
  | inr i =>
    simp only [termAt, translate, scalar_body, mul_pow]
    ring

theorem Homogeneous.potential {f : Coord n → ℂˣ} {c : ℂˣ} (h : Homogeneous f c)
    (x : Ambient n) : potential (translate f x) = (c:ℂ) * potential x := by
  simp only [MirrorPeriods.Index.potential,term_translate,h _,Finset.mul_sum]

theorem multiplier_even (he : n%2 ≠ 1) : multiplier n = 2 := by
  simp [multiplier,row,he,even]

theorem scale_homogeneous (n : ℕ) (z : ℂˣ) :
    Homogeneous (scaleFactor (n := n) z) (z^loopDegree n) := by
  rintro (s|i)
  · change (z ^ U n)^2 = z^loopDegree n
    rw [loopDegree,multiplier_even (isolated_even s),zpow_mul']
    norm_num
  simp only [scalarAt,scaleFactor,weight]
  rw [← zpow_mul', ← zpow_add, weight_equation]

theorem diag_homogeneous (g : Diagonal n) : Homogeneous (actionFactor g.val) 1 := by
  have hg : Preserves g.val := g.property
  rintro (s|i)
  · change g.val.1 ^ 2 = 1
    have h := hg.1
    rw [multiplier_even (isolated_even s)] at h
    simpa using h
  exact hg.2 i

theorem potential_fixed (g : Diagonal n) (x : Ambient n) :
    potential (translate (actionFactor g.val) x) = potential x := by
  simpa using (diag_homogeneous g).potential x

theorem target_ne (i : Position n) : arrowTarget i ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  have hl := loop_length n
  unfold arrowTarget at hh; split at hh <;> simp only at hh <;> omega

theorem target_twice_ne (i : Position n) : arrowTarget (arrowTarget i) ≠ i := by
  intro h
  have hh := congrArg Fin.val h
  have hl := loop_length n
  unfold arrowTarget at hh
  split at hh <;> simp only at hh <;> split at hh <;> simp only at hh <;> omega

theorem target_injective : Function.Injective (arrowTarget (r := (loop n).length)) := by
  intro i j h
  have hh := congrArg Fin.val h
  apply Fin.ext
  unfold arrowTarget at hh
  split at hh <;> split at hh <;> simp only at hh <;> omega

end MirrorPeriods.Index

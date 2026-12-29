import GridStrictMix
import GridMixMoment

/-! Every rich grid gives another rich grid with all entries positive
and all diagonal constraints strict. The denominator can grow as needed
for the fixed, strict price gap. -/
namespace QueensGrid
open QueensGeometry

theorem strict_rich {n D b x y : Nat} {X : Matrix}
    (hn : 0<n) (hd : 0<D) (hb : 0<b) (hy : 0<y)
    (ok : Admissible n D X) (h : RichGrid n D X x y b) :
    ∃ q C Y, 0<q ∧ 0<C ∧ Admissible q C Y ∧ RichGrid q C Y x y b ∧
      (∀ i j, AxisN q i → AxisN q j → ∃ w, ((i,j),w)∈Y ∧ 0<w ∧ w≤C) ∧
      ∀ f, f=plusLine ∨ f=diag → ∀ j, load Y f (2*j) < C := by
  obtain ⟨seed,full,low⟩ := strict_seed hn
  have m : 0 < 3 := by decide
  have up := blowup_ok ok m
  have lifted := refine_rich hn m ok h
  have d := Nat.mul_pos m hd
  have r : 0 < n*10 := Nat.mul_pos hn (by decide)
  obtain ⟨t,gap⟩ := mix_rich up seed lifted d r hb hy
  refine ⟨3*n,n*10*t*(3*D)+3*D*(n*10),_,Nat.mul_pos m hn,
    Nat.lt_of_lt_of_le (Nat.mul_pos d r) (Nat.le_add_left _ _),
    mix_ok up seed _ _,gap,mix_full_pos up seed full d _,mix_strict_lines up seed low d _⟩

#print axioms strict_rich
end QueensGrid

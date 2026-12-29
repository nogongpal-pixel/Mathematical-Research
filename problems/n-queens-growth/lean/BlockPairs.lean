import BlockShape

/-! Equal new sums or equal new differences imply equality of the two
ordinary micro labels by the common profile. Cancellation then recovers
the index of the block, and injectivity recovers the row. -/

namespace QueensBlocks
open QueensGeometry QueensOrient

variable {b n : Nat} {H : List (Micro n)} {c : Int}

abbrev Choice (n : Nat) := Fin 5 → Micro n

theorem block_before (b : Nat) (hlo : n ≤ 2*b) (hc : c = 0 ∨ c = 1)
    (prof : Profile n H) (F : Choice n) (ok : ∀ a, F a ∈ H)
    {a z : Fin 5} {x y : Fin n} (ord : a < z ∨ a = z ∧ x < y) :
    Before c (blockEdge b a (F a) x) (blockEdge b z (F z) y) := by
  have bad : a = z → x = y → False := by
    rintro rfl rfl
    omega
  have nz : (n:Int) ≠ 0 := by have := x.isLt; omega
  refine window_before hlo hc (edge_window _ _ _ _) (edge_window _ _ _ _) ?_ ?_ ?_ ?_
  · simp only [blockEdge]
    rcases ord with ha|⟨rfl,hy⟩
    · have := slice_lt x y (show (a.val:Int) < z.val by omega)
      omega
    omega
  · simp only [blockEdge]
    intro he
    obtain ⟨h,xy⟩ := slice_eq (u := outer a) (v := outer z) (F a x) (F z y) (by omega)
    have e := outer_inj a z h
    subst z
    exact bad rfl (prof.inj _ (ok a) _ _ xy)
  · simp only [blockEdge]
    intro he
    have h := prof.diff_eq _ (ok a) _ (ok z) x y
      (outer z - z.val - (outer a - a.val)) (by
        simp only [Int.sub_mul]
        omega)
    have e := outer_diff a z ((Int.mul_eq_mul_right_iff nz).mp (by
        simp only [Int.sub_mul]
        omega))
    subst z
    exact bad rfl (prof.diff _ (ok a) _ _ h)
  · simp only [blockEdge]
    intro he
    have h := prof.sum_eq _ (ok a) _ (ok z) x y
      (outer z + z.val - (outer a + a.val)) (by
        simp only [Int.sub_mul,Int.add_mul]
        omega)
    have e := outer_sum a z ((Int.mul_eq_mul_right_iff nz).mp (by
        simp only [Int.add_mul]
        omega))
    subst z
    exact bad rfl (prof.sum _ (ok a) x y (by omega))

theorem block_recover {F G : Choice n} {a z : Fin 5} {x y : Fin n}
    (he : blockEdge b a (F a) x = blockEdge b z (G z) y) : F a x = G a x := by
  obtain ⟨lo,hi⟩ := Prod.mk.inj he
  have h := slice_eq (u := (a.val:Int)) (v := (z.val:Int)) x y (by omega)
  have e : a = z := by omega
  have e' := h.2
  subst z y
  exact Fin.ext (by omega)

end QueensBlocks

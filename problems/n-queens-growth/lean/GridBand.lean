import GridTheorem

/-! Integer offsets from −n inclusive to n exclusive. The extra
empty diagonal has no normalized entropy cost. -/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding QueensUpper QueensAMGM

def band (n : Nat) : List Int := (List.range (2*n)).map (fun i : Nat => (i:Int) - n)
def remLine (D : Nat) (X : Matrix) (f : Cell → Int) (j : Int) := D - load X f (2*j)
def bandMoment (n D : Nat) (X : Matrix) (f : Cell → Int) :=
  mult (band n) (fun j => remLine D X f j ^ remLine D X f j)
def batch (n D : Nat) (X : Matrix) :=
  cellMoment X * (bandMoment n D X plusLine * bandMoment n D X diag)
def RichGrid (n D : Nat) (X : Matrix) (x y b : Nat) :=
  batch n D X * ((((b+1)^(b+1))^3 * (x*n))^(n*D)) <
    D^(3*(n*D)) * (((b^(b+1))^3 * y)^(n*D))

variable {n D : Nat} {X : Matrix} {j : Int} {f : Cell → Int}

theorem band_mem : j ∈ band n ↔ -(n:Int) ≤ j ∧ j < (n:Int) := by
  simp only [band,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩; omega
  intro h
  exact ⟨(j+n).toNat,by omega,by omega⟩

theorem band_nd (n : Nat) : (band n).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun {_ _} ne h => ne (by omega)))

theorem band_length (n : Nat) : (band n).length = 2*n := by simp [band]

theorem band_perm {xs ys : List Int} (h : xs.Nodup) (g : ys.Nodup)
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .refl _
    | cons y ys => exact False.elim (List.not_mem_nil ((same y).mpr List.mem_cons_self))
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    refine List.cons_perm_iff_perm_erase.mpr
      ⟨(same x).mp List.mem_cons_self, ih nd (g.erase x) ?_⟩
    intro i
    by_cases e : i = x
    · subst i
      exact iff_of_false fresh g.not_mem_erase
    rw [List.mem_erase_of_ne e, ← same i, List.mem_cons, or_iff_right e]


theorem band_top (n : Nat) : (signedLabels n).Perm ((n:Int) :: band n) := by
  apply band_perm (signed_nd n) (List.nodup_cons.mpr ⟨by rw [band_mem]; omega,band_nd n⟩)
  intro i
  rw [signed_mem,List.mem_cons,band_mem]
  omega

theorem band_bot (hn : 0 < n) : (band n).Perm (-(n:Int) :: signedLabels (n-1)) := by
  apply band_perm (band_nd n) (List.nodup_cons.mpr ⟨by rw [signed_mem]; omega,signed_nd _⟩)
  intro i
  rw [band_mem,List.mem_cons,signed_mem]
  omega

theorem empty_offset (ok : Admissible n D X) (hf : f=plusLine ∨ f=diag)
    (h : j ≤ -(n:Int) ∨ (n:Int) ≤ j) : remLine D X f j = D := by
  have zero : load X f (2*j) = 0 := by
    unfold load
    refine Eq.trans (total_congr (g := fun _ => 0) ?_) (by rw [total_const,Nat.mul_zero])
    intro p hp
    obtain ⟨⟨i,hi⟩,⟨l,hl⟩⟩ := ok.inside p hp
    apply if_neg
    rcases hf with rfl|rfl
    · unfold plusLine; omega
    · unfold diag; omega
  rw [remLine,zero,Nat.sub_zero]

theorem band_mass (ok : Admissible n D X) (hf : f=plusLine ∨ f=diag) :
    total (band n) (remLine D X f) = n*D := by
  have eq : total (signedLabels n) (remLine D X f) = (2*n+1-n)*D :=
    line_mass ok (Nat.sub_le n 1) hf
  have t : total (signedLabels n) (remLine D X f) = total ((n:Int)::band n) (remLine D X f) :=
    sum_perm ((band_top n).map _)
  rw [t,total_cons,empty_offset ok hf (Or.inr (Int.le_refl _)),
    show 2*n+1-n=n+1 by omega,Nat.succ_mul] at eq
  omega

theorem band_upper (ok : Admissible n D X) (hf : f=plusLine ∨ f=diag) :
    lineMoment n D X f = D^D * bandMoment n D X f := by
  have h := prod_perm ((band_top n).map (fun j => remLine D X f j ^ remLine D X f j))
  rw [List.map_cons,prod_cons,empty_offset ok hf (Or.inr (Int.le_refl _))] at h
  rw [lineMoment,moment_map]
  exact h

theorem band_lower (hn : 0 < n) (ok : Admissible n D X) (hf : f=plusLine ∨ f=diag) :
    bandMoment n D X f = D^D * lineMoment (n-1) D X f := by
  have h := prod_perm ((band_bot hn).map (fun j => remLine D X f j ^ remLine D X f j))
  rw [List.map_cons,prod_cons,empty_offset ok hf (Or.inl (Int.le_refl _))] at h
  rw [lineMoment,moment_map]
  exact h

end QueensGrid

import GridJensen
import GridBandTiles
import GridBlowup

/-! # Subdivision does not reduce the normalized entropy
The diagonal vectors interpolate between their old offsets. The shift
by one replaces one unused line by another, so both endpoint products
are identical. -/
namespace QueensGrid
open QueensChain QueensGeometry QueensUpper QueensMass QueensAMGM
variable {n m D x y b : Nat} {X : Matrix} {f : Cell → Int}

theorem tiles (hm : 0 < m) (ok : Admissible n D X) (hf : f=plusLine ∨ f=diag)
    (g : Nat → Nat) :
    mult (band (m*n)) (fun j => g (remLine (m*D) (blowup m X) f j)) =
    mult (band n) (fun j => mult (List.range m) (fun a =>
      g ((m-a)*remLine D X f j + a * remLine D X f (j+1)))) := by
  have perm := tile_perm n m hm
  refine Eq.trans (show _ = mult _ _ from prod_perm (perm.map
    (fun j => g (remLine (m*D) (blowup m X) f j)))) ?_
  rw [mult_flatMap]
  apply mult_congr
  intro j _
  rw [mult_map]
  apply mult_congr
  intro a ha
  rw [blowup_slack ok hf j (List.mem_range.mp ha)]

theorem refine_line (hn : 0 < n) (hm : 0 < m) (ok : Admissible n D X)
    (hf : f=plusLine ∨ f=diag) :
    bandMoment (m*n) (m*D) (blowup m X) f ≤
    m^((m*n)*(m*D)) * (bandMoment n D X f)^(m^2) := by
  have mp := tiles hm ok hf (fun a => m^a)
  simp only [mult_power,band_mass (blowup_ok ok hm) hf] at mp
  have split : total (List.range m) (fun a => m-a) + total (List.range m) (fun a => a) = m^2 := by
    rw [← total_add,← show total (List.range m) (fun _ => m) = m^2 by
      rw [total_const,List.length_range,Nat.pow_two]]
    exact QueensPadding.total_congr fun _ ha => Nat.sub_add_cancel (Nat.le_of_lt (List.mem_range.mp ha))
  have endpt : bandMoment n D X f = mult (band n)
      (fun j => remLine D X f (j+1) ^ remLine D X f (j+1)) :=
    (shift_mult hn ok hf (fun a => a^a)).symm
  rw [bandMoment,tiles hm ok hf (fun a => a^a),mp,← split,Nat.pow_add]
  conv => rhs; rhs; rhs; lhs; rw [endpt]
  rw [bandMoment,← power_product,← power_product,← mult_mul,← mult_power,← mult_mul]
  exact mult_mono fun j _ => interpolate _ _

theorem refine_batch (hn : 0<n) (hm : 0<m) (ok : Admissible n D X) :
    batch (m*n) (m*D) (blowup m X) ≤
      m^((m*n)*(m*D)) * m^((m*n)*(m*D)) * batch n D X ^ (m^2) := by
  rw [batch,blowup_cell]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (refine_line hn hm ok (.inl rfl)) (refine_line hn hm ok (.inr rfl)))) ?_
  rw [batch,Nat.mul_pow (cellMoment _),Nat.mul_pow (bandMoment _ _ _ _)]
  exact Nat.le_of_eq (by ac_rfl)

theorem refine_rich (hn : 0<n) (hm : 0<m) (ok : Admissible n D X)
    (h : RichGrid n D X x y b) : RichGrid (m*n) (m*D) (blowup m X) x y b := by
  let R := (m*n)*(m*D)
  have e : n*D*m^2=R := by unfold R; rw [Nat.pow_two]; ac_rfl
  have pass := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
    (show batch n D X * (((b+1)^(b+1))^3 * (x*n))^(n*D) <
      D^(3*(n*D)) * ((b^(b+1))^3*y)^(n*D) from h)
    (show m^2 ≠ 0 from Nat.ne_of_gt (Nat.pow_pos hm))) (Nat.pow_pos (n:=3*R) hm)
  rw [Nat.mul_pow (batch _ _ _),Nat.mul_pow (D^_),← Nat.pow_mul _ (n*D),
    ← Nat.pow_mul D,← Nat.pow_mul _ (n*D),Nat.mul_assoc 3,e] at pass
  unfold RichGrid
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (refine_batch hn hm ok)) ?_
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) (Nat.lt_of_lt_of_le pass (Nat.le_of_eq ?_))
  · rw [show ((b+1)^(b+1))^3 * (x*(m*n)) = m*(((b+1)^(b+1))^3*(x*n)) by ac_rfl,
      Nat.mul_pow m,show 3*R=R+R+R by omega,Nat.pow_add m,Nat.pow_add m]
    unfold R
    ac_rfl
  rw [Nat.mul_pow m]; unfold R; ac_rfl

#print axioms refine_rich
end QueensGrid

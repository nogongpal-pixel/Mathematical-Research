import GridBand

/-! Every strict lower rational test has a finite witness in the
normalization with exactly 2n signed offsets per family. -/
namespace QueensGrid
open QueensGeometry

variable {n D t x y b : Nat} {X : Matrix}

theorem normalize_batch (hn : 0 < n) (ok : Admissible n D X)
    (lo : n-1 ≤ t) (hi : t ≤ n) :
    gridMoment t D X * D^(3*(n*D)) = batch n D X * massPower n t D := by
  unfold gridMoment slackMoment batch massPower
  by_cases e : t=n
  · subst t
    rw [band_upper ok (.inl rfl),band_upper ok (.inr rfl),
      show (4*n+2-n)*D = D+D+3*(n*D) by
        rw [show 4*n+2-n = 1+1+3*n by omega,Nat.add_mul,Nat.mul_assoc 3,Nat.add_mul,Nat.one_mul],
      Nat.pow_add D (D+D),Nat.pow_add D D]
    ac_rfl
  rw [show t=n-1 by omega,band_lower hn ok (.inl rfl),band_lower hn ok (.inr rfl),
    show 3*(n*D)=D+D+(4*(n-1)+2-n)*D by
      rw [← Nat.mul_assoc,show 3*n=1+1+(4*(n-1)+2-n) by omega,
        Nat.add_mul,Nat.add_mul,Nat.one_mul],
    Nat.pow_add D (D+D),Nat.pow_add D D]
  ac_rfl

theorem noncover_witness (h : ¬Covers x y) :
    ∃ n D b X, 0<n ∧ 0<D ∧ 0<b ∧ Admissible n D X ∧ RichGrid n D X x y b := by
  apply Classical.byContradiction
  intro fail
  apply h
  intro n hn D hd X ok t lo hi b hb
  have gap : ¬ RichGrid n D X x y b := fun a => fail ⟨n,D,b,X,hn,hd,hb,ok,a⟩
  have bound := Nat.le_of_not_lt gap
  have adj (A B : Nat) : (A^(3*n)*B^n)^D = (A^3 * B)^(n*D) := by
    rw [Nat.pow_mul A,← Nat.mul_pow,← Nat.pow_mul]
  rw [adj,adj]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=3*(n*D)) hd)
  calc
    _ = massPower n t D * (D^(3*(n*D)) * ((b^(b+1))^3 * y)^(n*D)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ bound
    _ = _ := by
      rw [← Nat.mul_assoc (massPower _ _ _),Nat.mul_comm (massPower _ _ _),
        ← normalize_batch hn ok lo hi]; ac_rfl

#print axioms noncover_witness
end QueensGrid

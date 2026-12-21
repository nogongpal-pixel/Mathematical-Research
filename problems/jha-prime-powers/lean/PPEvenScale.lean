import PPBlockUnit
import PPResidues
import PPCenter

open Finset
namespace Four.Tower.PrimePower
open Centre
variable {p : ℕ} [hp : Fact p.Prime]

theorem redOne : Reduced p 1 1 :=
  ⟨1,1,hp.out.not_dvd_one,by norm_num,by norm_num⟩

theorem invDen (n : ℕ) (hn : ¬ p ∣ n) :
    Reduced p (n:ℚ)⁻¹ (n:R p)⁻¹ := by
  have hnq : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hn (h ▸ dvd_zero _))
  have hu := (ZMod.isUnit_iff_coprime n (p^4)).mpr ((hp.out.coprime_iff_not_dvd.mpr hn).symm.pow_right 4)
  exact ⟨1,n,hn,by simpa only [Int.cast_one] using inv_mul_cancel₀ hnq, by simpa [mul_comm] using (ZMod.mul_inv_of_unit _ hu).symm⟩

theorem redNat (n : ℕ) : Reduced p (n:ℚ) (n:R p) :=
  ⟨n,1,hp.out.not_dvd_one, by simp, by simp⟩

theorem redProd (n : ℕ) {f : ℕ → ℚ} {g : ℕ → R p}
    (h : ∀ i < n, Reduced p (f i) (g i)) :
    Reduced p (∏ i ∈ range n, f i) (∏ i ∈ range n, g i) := by
  induction n with
  | zero => simpa using redOne
  | succ n ih =>
    rw [prod_range_succ, prod_range_succ]
    exact reduced_mul (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- The p-1 units in the full block beginning at p*j. -/
def remBlock (p : ℕ) (c : ℚ) (j : ℕ) : ℚ :=
  ∏ i ∈ range (p-1), (1+(p:ℚ)^2*c/((p*j+i+1:ℕ):ℚ))

private theorem block_one (h5 : 5 < p) {c : ℚ} {k : R p} (hc : Reduced p c k) (j : ℕ) :
    Reduced p (remBlock p c j) 1 := by
  rw [← Four.PrimeBlocks.full_block_unit h5 j k]
  apply redProd
  intro i hi
  have hnd : ¬ p ∣ p*j+i+1 := by
    rw [show p*j+i+1=p*j+(i+1) by omega, Nat.dvd_add_right (dvd_mul_right p j)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h := reduced_mul (reduced_mul (reduced_mul (redNat p) (redNat p)) hc) (invDen _ hnd)
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, add_assoc, div_eq_mul_inv, pow_two] using Reduced.add hp.out redOne h

theorem E_extend (x : ℚ) (n l : ℕ) :
    E x (n+l) = E x n * ∏ i ∈ range l, (1+x/((n+i+1:ℕ):ℚ)) := by
  simp only [E, prod_range_add, Nat.cast_add, Nat.cast_one]

private theorem E_step (c : ℚ) (j : ℕ) :
    E ((p:ℚ)^2*c) (p*(j+1)) = E ((p:ℚ)^2*c) (p*j) * remBlock p c j *
      (1+(p:ℚ)*c/((j:ℚ)+1)) := by
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Nat.mul_succ, E_extend]
  conv_lhs => rhs; arg 1; rw [show p=p-1+1 by have := hp.out.pos; omega]
  rw [prod_range_succ, ← remBlock, mul_assoc]
  congr 2
  have hs : p*j+(p-1)+1=p*(j+1) := by rw [Nat.mul_succ]; have := hp.out.pos; omega
  rw [hs]
  push_cast
  field_simp

theorem even_full_scale (h5 : 5 < p) {c : ℚ} {k : R p} (hc : Reduced p c k) (j : ℕ) :
    ∃ z : ℚ, Reduced p z 1 ∧ E ((p:ℚ)^2*c) (p*j) = E ((p:ℚ)*c) j*z := by
  induction j with
  | zero => exact ⟨1, redOne, by simp [E]⟩
  | succ j ih =>
    obtain ⟨z,hz,he⟩ := ih
    refine ⟨z*remBlock p c j,by simpa using reduced_mul hz (block_one h5 hc j),?_⟩
    rw [E_step, he, E_succ]
    ring

theorem even_truncated_scale (h5 : 5 < p) {c : ℚ} {k : R p} (hc : Reduced p c k)
    {j : ℕ} (hj : 0 < j) :
    ∃ z : ℚ, Reduced p z 1 ∧ E ((p:ℚ)^2*c) (p*j-1) = E ((p:ℚ)*c) (j-1)*z := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨z,hz,he⟩ := even_full_scale h5 hc t
  refine ⟨z*remBlock p c t,by simpa using reduced_mul hz (block_one h5 hc t),?_⟩
  rw [show p*(t+1)-1 = p*t+(p-1) by rw [Nat.mul_succ]; have := hp.out.pos; omega, E_extend, he]
  rw [← remBlock, show t.succ-1=t by omega]
  ring

end Four.Tower.PrimePower

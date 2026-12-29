import TrackBound
import WidthPower

/-!
# Uniform choice of parameters for a polynomial-width tracking tolerance

Set W = width(k) and v = floor(k/W^(6+3C+d)). Take a jump scale B,
budget parameter L = Bv, horizon allowance s = k and threshold T = 16WL.
The same parameters work for every admissible list of signals and every
positive B. No bound on the dependence of B on k is needed.
-/
namespace QueensTrack
open QueensGrowth (width steps Eventually width_eventually)

private theorem quotient_budget {u k : Nat} (hu : 0 < u) (h : 16*(u*u) ≤ k) :
    2 < k/u ∧ 8*k ≤ (k/u)*(k/u) := by
  let v := k/u
  have large : 16*u ≤ v := (Nat.le_div_iff_mul_le hu).mpr (by rw [Nat.mul_assoc]; exact h)
  have ceiling : k ≤ 2*(v*u) := by
    have rem := Nat.mod_lt k hu
    have eq := Nat.div_add_mod k u
    have le := Nat.le_mul_of_pos_left u (show 0 < v by omega)
    rw [Nat.mul_comm u (k/u)] at eq
    change v*u + k%u = k at eq
    omega
  refine ⟨by change 2 < v; omega,?_⟩
  calc
    _ ≤ 8*(2*(v*u)) := Nat.mul_le_mul_left _ ceiling
    _ = v*(16*u) := by rw [show 16=8*2 by rfl]; ac_rfl
    _ ≤ v*v := Nat.mul_le_mul_left _ large

private theorem ceiling_scale {w v k : Nat} (d C : Nat) (hw : 2 ≤ w) (hv : 0 < v)
    (fit : w^(6+3*C+d)*v ≤ k) :
    (2+16*w*v)*(2*w^2)^C*w^d ≤ k := by
  have h : 2+16*w*v ≤ w^6*v := by
    have h₁ : 18 ≤ w^5 := Nat.le_trans (show 18 ≤ 2^5 by decide) (Nat.pow_le_pow_left hw _)
    have h₂ := Nat.mul_le_mul_right (w*v) h₁
    have h₃ := Nat.mul_pos (show 0 < w by omega) hv
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    omega
  have amp : 2*w^2 ≤ w^3 := by
    rw [Nat.pow_succ w 2, Nat.mul_comm (w^2)]
    exact Nat.mul_le_mul_right _ hw
  calc
    _ ≤ (w^6*v)*(w^3)^C*w^d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul h (Nat.pow_le_pow_left amp _))
    _ = w^(6+3*C+d)*v := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul]; ac_rfl
    _ ≤ k := fit

theorem eventual_monitor (d C : Nat) :
    Eventually (fun k => ∀ (xs : List Signal) (B : Nat), 0 < B →
      xs.length ≤ (2*k+1)^3 → (∀ g ∈ xs, (g []).natAbs ≤ B) →
      ∃ mon : Monitor k, mon.signals=xs ∧ mon.offset=B ∧ mon.B=B ∧ mon.C=C ∧
        ceiling mon * width k ^ d ≤ k*B) := by
  let r := 6+3*C+d
  obtain ⟨N,large⟩ := width_eventually (4+r*2)
  refine ⟨N,?_⟩
  intro k hk xs B hb few init
  let w := width k
  let u := w^r
  let v := k/u
  have hw : 2 ≤ w := by unfold w width; omega
  have hu : 0 < u := Nat.pow_pos (by omega : 0 < w)
  have h : 16*(u*u) ≤ k := by
    refine Nat.le_trans ?_ (large k hk)
    change 16*(w^r*w^r) ≤ w^(4+r*2)
    rw [Nat.pow_add w 4 (r*2),Nat.pow_mul w r 2,Nat.pow_two (w^r)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 4)
  obtain ⟨vmin,budget⟩ := quotient_budget hu h
  change 2 < v at vmin
  let L := B*v
  let T := 16*w*L
  have base : 2*B < L := by
    rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left vmin hb
  have cost : 2*k*((2*B)*(2*B)) ≤ L*L := by
    calc
      _ = 8*k*(B*B) := by rw [show 8 = 2*2*2 by rfl]; ac_rfl
      _ ≤ v*v*(B*B) := Nat.mul_le_mul_right _ budget
      _ = _ := by unfold L; ac_rfl
  have time : steps k ≤ k*(8*width k) :=
    Nat.le_trans (Nat.sub_le k _) (Nat.le_mul_of_pos_right _ (by change 0 < 8*w; omega))
  have size : 2*(8*width k)*L ≤ T := by
    rw [← Nat.mul_assoc 2 8]
    exact Nat.le_refl _
  let mon : Monitor k := ⟨xs,C,B,B,B,L,T,k,few,base,cost,time,size,init⟩
  refine ⟨mon,rfl,rfl,rfl,rfl,?_⟩
  have fit : w^(6+3*C+d)*v ≤ k := Nat.mul_div_le k u
  calc
    _ = ((2+16*w*v)*(2*w^2)^C*w^d)*B := by
      change (B+B+16*w*(B*v))*(2*w^2)^C*w^d = _
      rw [← Nat.two_mul B,show 16*w*(B*v) = 16*w*v*B by ac_rfl,← Nat.add_mul]
      ac_rfl
    _ ≤ k*B := Nat.mul_le_mul_right _ (ceiling_scale d C hw (by omega) fit)

#print axioms eventual_monitor
end QueensTrack

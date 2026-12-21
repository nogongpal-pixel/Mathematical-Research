import PPApery
import PPCubic
import Mathlib.Data.Nat.Choose.Dvd
open Finset
namespace Four.Apery
variable {p : ℕ} [hp : Fact p.Prime]

private theorem cop (h5 : 5 < p) {i : ℕ} (hi : i < p/2) :
    (i+1).Coprime p ∧ ((p/2).choose (i+1)).Coprime p ∧
    ((p/2+(i+1)).choose (i+1)).Coprime p ∧ (i+1).centralBinom.Coprime p := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  exact ⟨(hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,
    (hp.out.coprime_choose_of_lt (by omega) (by omega)).symm,
    (hp.out.coprime_choose_of_lt (by omega) (by omega)).symm,
    (hp.out.coprime_choose_of_lt (by omega : 2*(i+1) < p) (by omega)).symm⟩

private theorem nonzero_of_coprime {d : ℕ} (hd : d.Coprime p) : (d:ZMod p)≠0 := by
  intro h
  exact (hp.out.coprime_iff_not_dvd.mp hd.symm) ((ZMod.natCast_eq_zero_iff ..).mp h)

private theorem half_columns (h5 : 5 < p) (k : ℕ) (hk : k ≤ p/2) :
    ((p/2).choose k:ZMod p)*(-4)^k=(k.centralBinom:ZMod p) ∧
    ((p/2+k).choose k:ZMod p)*4^k=(k.centralBinom:ZMod p) := by
  let m := p/2
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hm : 2*(m:ZMod p)+1=0 := by
    have hh : 2*m+1=p := by dsimp [m];omega
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ZMod.natCast_self] using
      congrArg (fun t:ℕ => (t:ZMod p)) hh
  induction k with
  | zero => simp [Nat.centralBinom_zero]
  | succ k ih =>
    obtain ⟨hL,hR⟩ := ih (by omega)
    have hu : ((k:ZMod p)+1)≠0 := by simpa using nonzero_of_coprime (cop h5 (by omega : k<p/2)).1
    have hB := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_centralBinom_succ k)
    have hA := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.choose_succ_right_eq m k)
    have hC := congrArg (fun t:ℕ => (t:ZMod p)) (Nat.succ_mul_choose_eq (m+k) k)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_succ,
      Nat.cast_sub (show k≤m by dsimp [m];omega)] at hA hB hC
    norm_num only [Nat.cast_zero, zero_add, one_add_one_eq_two] at hB
    change ((m:ZMod p)+k+1)*((m+k).choose k:ZMod p) = ((m+k+1).choose (k+1):ZMod p)*((k:ZMod p)+1) at hC
    change (m.choose (k+1):ZMod p)*(-4)^(k+1) = _ ∧ ((m+k+1).choose (k+1):ZMod p)*4^(k+1) = _
    change (m.choose k:ZMod p)*(-4)^k = _ at hL
    change ((m+k).choose k:ZMod p)*4^k = _ at hR
    constructor
    · apply mul_left_cancel₀ hu
      rw [hB, pow_succ, ← hL]
      linear_combination (norm := ring_nf) (-4)*(-4:ZMod p)^k*hA -
        2*(m.choose k:ZMod p)*(-4)^k*hm
    · apply mul_left_cancel₀ hu
      rw [hB, pow_succ, ← hR]
      linear_combination (norm := ring_nf) -4*(4:ZMod p)^k*hC +
        2*((m+k).choose k:ZMod p)*4^k*hm

private theorem sum_quot (s : Finset ℕ) (a : ℕ → ℤ) (d : ℕ → ℕ)
    (hd : ∀ i∈s, (d i).Coprime p) :
    Rat.zmodOf p (∑ i ∈ s, ((a i:ℤ):ℚ)/(d i:ℕ)) =
      ∑ i ∈ s, (a i:ZMod p)/(d i:ℕ) := by
  have hz (i) (hi:i∈s) : d i≠0 := fun h =>
    hp.out.coprime_iff_not_dvd.mp (hd i hi).symm (h ▸ dvd_zero _)
  rw [Rat.zmodOf_sum _ _ (fun i hi => (Rat.isModIntegral_and_dvd_num_of_eq_div
    (hz i hi) (hd i hi) rfl).1)]
  apply sum_congr rfl
  intro i hi
  exact Rat.zmodOf_eq_intCast_mul_inv_of_eq_div (hz i hi) (hd i hi) rfl

private theorem fraction_identity {K : Type*} [Field K] (q s l r L R c t : K)
    (ht : t ≠ 0) (hL : L ≠ 0) (hR : R ≠ 0) (hc : c ≠ 0)
    (hq : q=s*(l*r)) (h : (L*l)*(R*r)=c*c) :
    q/(t*c^2) = s/(t*L*R) := by
  apply (div_eq_div_iff (mul_ne_zero ht (pow_ne_zero _ hc))
    (mul_ne_zero (mul_ne_zero ht hL) hR)).mpr
  rw [hq]
  linear_combination s*t*h

/-- Sun's inverse-square sum equals five times the alternating single-binomial
sum plus twice the ordinary cubic harmonic sum, in the prime field. -/
theorem inverse_reduction (h5 : 5 < p) :
    ∑ i ∈ range (p/2), (16:ZMod p)^(i+1)/
      (((i:ZMod p)+1)^3 * ((i+1).centralBinom:ZMod p)^2) =
      5* ∑ i ∈ range (p/2), (-1:ZMod p)^(i+1)/
        (((i:ZMod p)+1)^3 * ((i+1).centralBinom:ZMod p)) -
      4*Rat.zmodOf p (_root_.bernoulli (p-3)) := by
  let m := p/2
  let A (i:ℕ) := (-1:ℤ)^(i+1)
  let L (i:ℕ) := (i+1)^3 * m.choose (i+1) * (m+(i+1)).choose (i+1)
  let D (i:ℕ) := (i+1)^3 * (i+1).centralBinom
  let B (i:ℕ) := 5*A i+2*(i+1).centralBinom
  have hl (i) (hi:i∈range m) : (L i).Coprime p := by
    obtain ⟨e,f,g,_⟩ := cop h5 (mem_range.mp hi)
    exact ((e.pow_left 3).mul_left f).mul_left g
  have hd (i) (hi:i∈range m) : (D i).Coprime p := by
    obtain ⟨e,_,_,g⟩ := cop h5 (mem_range.mp hi)
    exact (e.pow_left 3).mul_left g
  have he := binomial_identity m
  have eqn : (∑ i ∈ range m, (A i:ℚ)/(L i:ℕ)) = ∑ i ∈ range m, (B i:ℚ)/(D i:ℕ) := by
    calc
      _ = ∑ i ∈ range m, (-1:ℚ)^(i+1)/(((i:ℚ)+1)^3*(m.choose (i+1):ℚ)*((m+(i+1)).choose (i+1):ℚ)) := by
        simp [A,L]
      _ = _ := he
      _ = _ := by
        rw [mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hz : ((i+1).centralBinom:ℚ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos _).ne'
        change ((5:ℚ)*((-1:ℚ)^(i+1)/(((i:ℚ)+1)^3*((i+1).centralBinom:ℚ))) +
          2*(1/((i:ℚ)+1)^3)) = _
        dsimp [B,A,D]
        push_cast
        field_simp
  have eqm := congrArg (Rat.zmodOf p) eqn
  rw [sum_quot _ A L hl,sum_quot _ B D hd] at eqm
  have hu := Four.Tower.PrimePower.Cubic.half_cubic_bernoulli h5
  calc
    _ = ∑ i ∈ range m, (A i:ZMod p)/(L i:ℕ) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨u,v⟩ := half_columns h5 (i+1) (mem_range.mp hi)
      obtain ⟨h0,h1,h2,h3⟩ := cop h5 (mem_range.mp hi)
      have h0' := nonzero_of_coprime h0
      have h1' := nonzero_of_coprime h1
      have h2' := nonzero_of_coprime h2
      have h3' := nonzero_of_coprime h3
      dsimp only [A,L]
      push_cast at *
      apply fraction_identity (l:=(-4:ZMod p)^(i+1)) (r:=(4:ZMod p)^(i+1)) _ _ _ _ _ _
        (pow_ne_zero _ h0') h1' h2' h3'
      · rw [←mul_pow,←mul_pow]
        norm_num
      · exact congrArg₂ (·*·) u v
    _ = _ := eqm
    _ = _ := by
      rw [show 4*Rat.zmodOf p (_root_.bernoulli (p-3)) =
            -2*(∑ i∈range m, ((i:ZMod p)+1)⁻¹^3) by dsimp [m];rw [hu];ring]
      rw [show 5*(∑ i∈range (p/2), (-1:ZMod p)^(i+1)/(((i:ZMod p)+1)^3*((i+1).centralBinom:ZMod p))) -
        -2*(∑ i∈range m, ((i:ZMod p)+1)⁻¹^3) = 5*(∑ i∈range m, (-1:ZMod p)^(i+1)/(((i:ZMod p)+1)^3*((i+1).centralBinom:ZMod p))) +
        2*(∑ i∈range m, ((i:ZMod p)+1)⁻¹^3) by dsimp [m];ring, mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      obtain ⟨h0,_,_,h3⟩ := cop h5 (mem_range.mp hi)
      have h0' := nonzero_of_coprime h0
      have h3' := nonzero_of_coprime h3
      dsimp only [B,A,D]
      push_cast at *
      field_simp

end Four.Apery

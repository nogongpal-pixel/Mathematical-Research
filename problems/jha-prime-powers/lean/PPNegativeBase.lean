import PPNegAlign
import PPGlaisher
import Mathlib.Data.Nat.Choose.Dvd

noncomputable section
namespace Four.Tower.PrimePower
open Centered Centre Finset Harmonic
open private neg_unit neg_at nr height_at from PPNegAlign
variable {p : ℕ} [hp : Fact p.Prime]

def negSign : Kind → ℤ | .IX => -1 | _ => 1
def momentDen (s : ℕ) := s^3 * s.centralBinom^2
def negWeight (p s : ℕ) : R p := (16:R p)^s * ((8*momentDen s:ℕ):R p)⁻¹

private theorem denCoprime (h5 : 5<p) {s : ℕ} (hs : 0<s) (hm : s≤p/2) :
    (8*momentDen s).Coprime p := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have h2 : Nat.Coprime 2 p := (hp.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  have hc : s.centralBinom.Coprime p := (hp.out.coprime_choose_of_lt (by omega : 2*s<p) (by omega)).symm
  have hu := (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs (by omega))).symm
  exact (h2.pow_left 3).mul_left ((hu.pow_left 3).mul_left (hc.pow_left 2))

private theorem negative_entry (j : Kind) (h5 : 5<p) {s : ℕ} (hs : 0<s) (hm : s≤p/2) :
    (canonicalRow p j).neg 1 s = (p:R p)^3 * (negSign j:R p) * negWeight p s := by
  have hle : s≤half p 1 := by simpa [half] using hm
  let F := negativeFactors j (half p 1) (s-1)
  have hF : UnitOne p F := neg_unit j h5 (by omega)
  obtain ⟨e,he⟩ := hF
  let d := 8*momentDen s
  let n : ℤ := (p:ℤ)^3 * negSign j * (16:ℤ)^s
  let b : ℚ := (n:ℚ)/d
  have hd : d.Coprime p := denCoprime h5 hs hm
  have hdq : (d:ℚ) ≠ 0 := by
    have hc := Nat.centralBinom_pos s
    exact Nat.cast_ne_zero.mpr (show 0<d by dsimp [d,momentDen]; positivity).ne'
  have hu := (ZMod.isUnit_iff_coprime d (p^4)).mpr (hd.pow_right 4)
  have hb : Reduced p b ((p:R p)^3*(negSign j:R p)*negWeight p s) := by
    refine ⟨n,d,hp.out.coprime_iff_not_dvd.mp hd.symm,div_mul_cancel₀ _ hdq,?_⟩
    change (n:R p) = (p:R p)^3*(negSign j:R p)*((16:R p)^s*(d:R p)⁻¹)*d
    simp only [n, Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat, mul_assoc,
      mul_comm (d:R p)⁻¹ (d:R p), ZMod.mul_inv_of_unit _ hu, mul_one]
  have hQ : nr j (half p 1) s = b*F := by
    have h := neg_at j (half p 1) s hs hle
    rw [height_at 1 h5,pow_one,a_eq] at h
    rw [h]
    have hf : (1/4:ℚ)^s = ((4:ℚ)^s)⁻¹ := by rw [one_div,inv_pow]
    have hg : (16:ℚ)^s = ((4:ℚ)^s)^2 := by rw [←pow_mul, mul_comm s 2, pow_mul]; norm_num
    have hs' : (s:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hc : (s.centralBinom:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos _).ne'
    change _ = ((n:ℚ)/d)*F
    dsimp only [n,d,momentDen,F]
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat, hf,hg, show bin s = (s.centralBinom:ℚ) from rfl]
    cases j <;> norm_num only [e₁,e₂,negSign,Int.cast_neg,Int.cast_one] <;> field_simp <;> ring
  have hB := reduced_mul hb he
  rw [←hQ] at hB
  have h4 : (p:R p)^4 = 0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  have eq := (reduce_nonneg (reduced_nonnegative hB)).unique hp.out hB
  simp only [canonicalRow,if_neg hs.ne']
  change rationalResidue p (nr j (half p 1) s) = _
  rw [eq]
  linear_combination (norm := ring_nf) (negSign j:R p)*negWeight p s*e*h4

theorem negative_initial (j : Kind) (h5 : 5<p) :
    ∑ i ∈ range (p/2+1), (canonicalRow p j).neg 1 i =
      (p:R p)^3 * (negSign j:R p) * ∑ i ∈ range (p/2), negWeight p (i+1) := by
  rw [sum_range_succ',(canonical_origin (p:=p) j 1).2, add_zero, mul_sum]
  apply sum_congr rfl
  intro i hi
  exact negative_entry j h5 (by omega) (mem_range.mp hi)

/-- The cubic inverse binomial moment in the prime field. -/
def inverseMoment (p : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ i ∈ range (p/2), (16:ZMod p)^(i+1) /
    (((i:ZMod p)+1)^3 * ((i+1).centralBinom:ZMod p)^2)

theorem negative_bernoulli_of_moment (j : Kind) (h5 : 5<p)
    (hSun : inverseMoment p = -14 * Rat.zmodOf p (_root_.bernoulli (p-3))) :
    4*(∑ i ∈ range (p/2+1), (canonicalRow p j).neg 1 i) =
      -7*(negSign j:R p)*(p:R p)^3*rationalResidue p (_root_.bernoulli (p-3)) := by
  let B := _root_.bernoulli (p-3)
  let W := ∑ i ∈ range (p/2), negWeight p (i+1)
  have hinv (x : R p) (hx : IsUnit x) : proj p x⁻¹ = (proj p x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [←map_mul,ZMod.mul_inv_of_unit _ hx,map_one]
  have hb : proj p (rationalResidue p B) = Rat.zmodOf p B := by
    have hu := (ZMod.isUnit_iff_coprime B.den (p^4)).mpr
      ((hp.out.coprime_iff_not_dvd.mpr (bernoulli_den_unit hp.out (by omega : p-3+1<p))).symm.pow_right 4)
    rw [rationalResidue,map_mul,map_intCast,hinv _ hu,map_natCast,Rat.zmodOf_def]
  have hw : 8 * proj p W = inverseMoment p := by
    dsimp only [W,inverseMoment]
    rw [map_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    let s := i+1
    have hi' : s≤p/2 := mem_range.mp hi
    have hcop := denCoprime h5 (show 0<s by omega) hi'
    have hu := (ZMod.isUnit_iff_coprime (8*momentDen s) (p^4)).mpr (hcop.pow_right 4)
    have hne : ((8*momentDen s:ℕ):ZMod p) ≠ 0 := by
      intro hz
      exact (hp.out.coprime_iff_not_dvd.mp hcop.symm) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    rw [← Nat.cast_succ]
    change 8*proj p ((16:R p)^s*((8*momentDen s:ℕ):R p)⁻¹) =
      (16:ZMod p)^s / ((s:ZMod p)^3*(s.centralBinom:ZMod p)^2)
    rw [map_mul,map_pow, map_ofNat,hinv _ hu,map_natCast]
    simp only [momentDen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hne ⊢
    have h8 := left_ne_zero_of_mul hne
    have hd := right_ne_zero_of_mul hne
    field_simp
  have hdiv : (p:R p) ∣ 4*W+7*rationalResidue p B := by
    apply dvd_proj.mpr
    rw [map_add,map_mul,map_mul,map_ofNat,map_ofNat,hb]
    have h2 : (2:ZMod p) ≠ 0 := by
      intro h
      have hh : ((2:ℕ):ZMod p) = 0 := by simpa using h
      exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff ..).mp hh)
    have hh : (2:ZMod p)*(4*proj p W+7*Rat.zmodOf p B) = 0 := by
      linear_combination hw + hSun
    exact (mul_eq_zero.mp hh).resolve_left h2
  obtain ⟨e,he⟩ := hdiv
  rw [negative_initial j h5]
  have h4 : (p:R p)^4 = 0 := by rw [←Nat.cast_pow];exact ZMod.natCast_self _
  change 4*((p:R p)^3*(negSign j:R p)*W) = -7*(negSign j:R p)*(p:R p)^3*rationalResidue p B
  linear_combination (norm := ring_nf) (p:R p)^3*(negSign j:R p)*he + (negSign j:R p)*e*h4

end Four.Tower.PrimePower

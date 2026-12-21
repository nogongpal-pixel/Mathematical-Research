import PPCubic
import TowerHarmonicField

/-! Inverse-square evaluations obtained from doubling and reflection of the
nonzero residues. All intermediate divisions are by units modulo p⁴. -/
namespace Four.Tower.PrimePower
open Four.Tower.Harmonic Finset
variable {p : ℕ} [hp : Fact p.Prime]

private def recp (p n : ℕ) : R p := (n:R p)⁻¹
def harmMoment (p k n : ℕ) : R p := ∑ i ∈ range n, recp p (i+1)^k

private theorem unit_abs {i : ℕ} (hi : 0 < i) (hi' : i < p) :
    (i:R p)*recp p i=1 := ZMod.mul_inv_of_unit _ (cast_unit hp.out _ hi hi')

private theorem sum_halves {K : Type*} [AddCommMonoid K] (m : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (m+m), f (i+1) =
    ∑ i ∈ range m, (f (i+1)+f (m+m+1-(i+1))) := by
  rw [sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => f (m+i+1))]
  apply sum_congr rfl;intro i hi;congr 1;have := mem_range.mp hi;omega

private theorem sum_parity {K : Type*} [AddCommMonoid K] (m : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (m+m), f (i+1) =
    ∑ i ∈ range m, (f (2*(i+1))+f (m+m+1-2*(i+1))) := by
  have hh (n : ℕ) : ∑ i ∈ range (n+n),f (i+1) =
      ∑ i ∈ range n,f (2*(i+1)) + ∑ i ∈ range n,f (2*i+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show (n+1)+(n+1)=(n+n)+1+1 by omega,sum_range_succ,sum_range_succ,ih,
        sum_range_succ (f:=fun i => f (2*(i+1))), sum_range_succ (f:=fun i => f (2*i+1))]
      simp only [show n+n+1=2*n+1 by omega]
      abel
  rw [hh,sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun i => f (2*i+1))]
  apply sum_congr rfl;intro i hi;congr 1;have := mem_range.mp hi;omega

private theorem refl_sq {x : ℕ} (hx : 0<x) (hlt : x<p) :
    (p:R p)^2 ∣ recp p x ^2 + recp p (p-x)^2 -
      (2*recp p x^2+2*(p:R p)*recp p x^3) := by
  let a := recp p x
  let b := recp p (p-x)
  have hA : (x:R p)*a=1 := unit_abs hx hlt
  have hB : ((p:R p)-x)*b=1 := by
    simpa only [Nat.cast_sub hlt.le] using unit_abs (p:=p) (i:=p-x) (by omega) (by omega)
  have hu : a+b=(p:R p)*a*b := by linear_combination -b*hA - a*hB
  refine ⟨a^2*b*(b-2*a),?_⟩
  change a^2 + b^2 - (2*a^2+2*(p:R p)*a^3) = _
  linear_combination (norm := ring_nf) (b-a+(p:R p)*a*(b-2*a))*hu

private theorem double_inv {x : ℕ} (hx : 0<x) (hlt : 2*x<p) :
    2 * recp p (2*x) = recp p x := by
  have ha := unit_abs (p:=p) hx (by omega)
  have hb := unit_abs (p:=p) (i:=2*x) (by omega) hlt
  rw [Nat.cast_mul,Nat.cast_ofNat] at hb
  linear_combination (recp p x)*hb - (2*recp p (2*x))*ha

private theorem cmp {N : ℕ} (hm : N+N+1=p) :
    (p:R p)^2 ∣ harmMoment p 2 (N+N) - (2*harmMoment p 2 N +
      2*(p:R p)*harmMoment p 3 N) ∧
    (p:R p)^2 ∣ 4 * harmMoment p 2 (N+N) - (2*harmMoment p 2 N +
      (p:R p)*harmMoment p 3 N) := by
  constructor
  · unfold harmMoment
    rw [sum_halves N (fun i => recp p i^2),hm]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply dvd_sum
    intro i hi
    have _ := mem_range.mp hi
    exact refl_sq (p:=p) (x:=i+1) (by omega) (by omega)
  · unfold harmMoment
    rw [sum_parity N (fun i => recp p i^2),hm]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply dvd_sum
    intro i hi
    have _ := mem_range.mp hi
    have hl : 2*(i+1)<p := by omega
    obtain ⟨e,he⟩ := refl_sq (p:=p) (x:=2*(i+1)) (by omega) hl
    rw [← double_inv (by omega : 0 < i+1) hl]
    exact ⟨4*e,by linear_combination (norm := ring_nf) 4*he⟩

theorem cubered (h5 : 5 < p) :
    (p:R p) ∣ harmMoment p 3 (p/2) + 2*rationalResidue p (_root_.bernoulli (p-3)) := by
  apply dvd_proj.mpr
  let B := _root_.bernoulli (p-3)
  have hu : IsUnit (B.den:R p) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.out.coprime_iff_not_dvd.mpr (bernoulli_den_unit hp.out (by omega : p-3+1<p))).symm.pow_right 4)
  have hinv (x : R p) (hx : IsUnit x) : proj p x⁻¹ = (proj p x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul,ZMod.mul_inv_of_unit _ hx,map_one]
  have hb : proj p (rationalResidue p B) = Rat.zmodOf p B := by
    rw [rationalResidue,map_mul,map_intCast,hinv _ hu,map_natCast,Rat.zmodOf_def]
  have hsum : proj p (harmMoment p 3 (p/2)) = ∑ i ∈ range (p/2), ((i:ZMod p)+1)⁻¹^3 := by
    rw [harmMoment,map_sum]
    apply sum_congr rfl;intro i hi
    rw [recp,map_pow,hinv _ (cast_unit hp.out (i+1) (by omega) (by have := mem_range.mp hi;omega)),
      map_natCast,Nat.cast_succ]
  change proj p (harmMoment p 3 (p/2)+2*rationalResidue p B)=0
  rw [map_add,map_mul,map_ofNat,hb,hsum,Cubic.half_cubic_bernoulli h5]
  dsimp [B];ring

/-- Half-interval and full inverse-square sums, expressed modulo p²
with the factor three cleared. -/
theorem square_bernoulli (h5 : 5 < p) :
    let B := rationalResidue p (_root_.bernoulli (p-3))
    (p:R p)^2 ∣ 3*harmMoment p 2 (p/2) -7*(p:R p)*B ∧
    (p:R p)^2 ∣ 3*harmMoment p 2 (p-1) -2*(p:R p)*B := by
  dsimp only
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hm : p/2+p/2+1=p := by omega
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := cmp hm
  obtain ⟨c,hc⟩ := cubered h5
  have H : 2*(3*harmMoment p 2 (p/2)-7*(p:R p)*rationalResidue p (_root_.bernoulli (p-3))) =
      (p:R p)^2*(b-4*a-7*c) := by
    linear_combination (norm := ring_nf) hb-4*ha-7*(p:R p)*hc
  have h₂ : IsUnit (2:R p) := by simpa using cast_unit hp.out 2 (by omega) (by omega)
  have H2 := congrArg (fun z : R p => 2⁻¹*z) H
  dsimp only at H2
  rw [← mul_assoc,ZMod.inv_mul_of_unit _ h₂,one_mul] at H2
  refine ⟨⟨2⁻¹*(b-4*a-7*c),by linear_combination (norm:=ring_nf) H2⟩,?_⟩
  rw [show p-1=p/2+p/2 by omega]
  refine ⟨b-a-c,?_⟩
  linear_combination (norm:=ring_nf) hb-ha-(p:R p)*hc


theorem harmonic_bernoulli (h5 : 5 < p) :
    (p:R p)^3 ∣ 3*harmonic p (p-1) + (p:R p)^2*rationalResidue p (_root_.bernoulli (p-3)) := by
  let m := p/2
  have hodd := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have hm : m+m+1=p := by dsimp [m];omega
  have hs (i : ℕ) (hi : i<m) : (p:R p)^3 ∣ recp p (i+1) + recp p (p-(i+1)) +
      (p:R p)*recp p (i+1)^2 + (p:R p)^2*recp p (i+1)^3 := by
    let a := recp p (i+1)
    let b := recp p (p-(i+1))
    have hA : ((i+1:ℕ):R p)*a=1 := unit_abs (by omega) (by omega)
    have hB : ((p:R p)-(i+1:ℕ))*b=1 := by
      simpa only [Nat.cast_sub (by omega : i+1≤p)] using
        unit_abs (p:=p) (i:=p-(i+1)) (by omega) (by omega)
    have hu : a+b=(p:R p)*a*b := by linear_combination -b*hA - a*hB
    refine ⟨a^3*b,?_⟩
    change a+b+(p:R p)*a^2+(p:R p)^2*a^3 = _
    linear_combination (norm:=ring_nf) (1+(p:R p)*a+(p:R p)^2*a^2)*hu
  have ht : (p:R p)^3 ∣ harmonic p (p-1)+(p:R p)*harmMoment p 2 m+
      (p:R p)^2*harmMoment p 3 m := by
    rw [show harmonic p (p-1) = ∑ i ∈ range (p-1), recp p (i+1) by simp only [harmonic,recp,Nat.cast_succ]]
    rw [show p-1=m+m by omega,sum_halves m (recp p),hm]
    simp only [harmMoment,mul_sum,←sum_add_distrib]
    exact dvd_sum (fun i hi => hs i (mem_range.mp hi))
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := (square_bernoulli (p:=p) h5).1
  obtain ⟨c,hc⟩ := cubered h5
  dsimp only [m] at ha
  refine ⟨3*a-b-3*c,?_⟩
  linear_combination (norm:=ring_nf) 3*ha-(p:R p)*hb-3*(p:R p)^2*hc

end Four.Tower.PrimePower

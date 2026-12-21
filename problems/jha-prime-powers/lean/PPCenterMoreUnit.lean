import PPCenterMore
import PPCenterUnit
namespace Four.Tower.Centre
open Four.Tower.PrimePower
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma num_order {a : ℕ} (ha : ¬p ∣ a) : padicValRat p (a:ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd ha]; rfl

private lemma frac_unit (h5 : 5 < p) (r k : ℕ) (hk : k < p^r) (a : ℕ) (ha : ¬ p ∣ a) :
    UnitOne p (E (a*((p:ℚ)^r)/2) k) := by
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have ha0 : a ≠ 0 := fun e => ha (e ▸ dvd_zero _)
  have ha0' : (a:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  rw [show (a:ℚ)*(p:ℚ)^r/2=(a/2)*(p:ℚ)^r by ring]
  apply E_unit hk (div_ne_zero ha0' (by norm_num))
  rw [padicValRat.div ha0' (by norm_num),num_order ha, show padicValRat p (2:ℚ)=0 from num_order h2]; simp

private lemma inv_pow_unit (h5 : 5 < p) (r j : ℕ) :
    UnitOne p ((1/(2:ℚ)^j)^(p^r-1)) := by
  have h2 : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have pw := (power_unit r (a:=2^j) (fun h => h2 (hp.out.dvd_of_dvd_pow h))).inv
  simpa [one_div,inv_pow] using pw

theorem center9_unit (h5 : 5 < p) (r : ℕ) :
    ∃ e : R p, Reduced p (X K₀ (p^r) ((p^r)/2+1) / (p:ℚ)^(2*r)) (3+(p:R p)*e) := by
  let n := p^r
  let m := n/2
  have hn : 2*m+1=n := by
    have := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
    dsimp [m,n]; omega
  have he := center9 m
  dsimp only at he
  rw [show 2*m=n-1 by omega,show n-1+1=n by omega] at he
  change ∃ e:R p, Reduced p (X K₀ n (m+1)/(p:ℚ)^(2*r)) _
  rw [Nat.mul_comm 2 r,pow_mul, ← Nat.cast_pow]
  change ∃ e:R p, Reduced p (X K₀ n (m+1)/(n:ℚ)^2) _
  rw [he]
  have pf : UnitOne p ((1/1024:ℚ)^(n-1)) := by
    convert inv_pow_unit h5 r 10 using 1
  have er := E_unit (p:=p) (r:=r) (k:=n-1) (by omega) (b:=1) (by decide) (padicValRat.one)
  have hf := frac_unit h5 r (n-1) (by omega) 1 hp.out.not_dvd_one
  have hs := frac_unit h5 r (n-1) (by omega) 3 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  simp only [one_mul,Nat.cast_one] at hf er
  obtain ⟨u,hu⟩ := ((pf.mul (er.pow 3)).mul hf).mul hs
  have h3 : Reduced p 3 3 := by refine ⟨3,1,hp.out.not_dvd_one,?_,?_⟩ <;> norm_num
  refine ⟨3*u,?_⟩
  convert reduced_mul h3 hu using 1 <;> push_cast [n] <;> ring

theorem center8_unit (h5 : 5 < p) (r : ℕ) :
    ∃ e : R p, Reduced p (X D₀ (p^r) ((p^r)/2) / (p:ℚ)^(2*r)) ((4:R p)⁻¹+(p:R p)*e) := by
  let n := p^r
  let m := n/2
  have hn : 2*m+1=n := by
    have := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
    dsimp [m,n]; omega
  have he := center8 m
  dsimp only at he
  rw [show 2*m=n-1 by omega,show n-1+1=n by omega] at he
  have pf : UnitOne p ((1/65536:ℚ)^(n-1)) := by
    convert inv_pow_unit h5 r 16 using 1
  have er := E_unit (p:=p) (r:=r) (k:=n-1) (by omega) (b:=1) (by decide) (padicValRat.one)
  have hf := frac_unit h5 r (n-1) (by omega) 1 hp.out.not_dvd_one
  have dn := E_unit (p:=p) (r:=r) (k:=m) (by omega) (b:=-1) (by decide) (by rw [padicValRat.neg,padicValRat.one])
  have dp := E_unit (p:=p) (r:=r) (k:=m) (by omega) (b:=1) (by decide) (padicValRat.one)
  simp only [one_mul,neg_one_mul,Nat.cast_one] at hf er dn dp
  obtain ⟨u,hu⟩ := ((((pf.mul (er.pow 3)).mul hf).mul (dn.pow 3)).mul (dp.pow 2).inv)
  have H : Reduced p (4*(X D₀ n m/(n:ℚ)^2)) (1+(p:R p)*u) := by
    rw [he]; simpa only [n,Nat.cast_pow,div_eq_mul_inv] using hu
  have h4 : ¬p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h4u : IsUnit (4:R p) := (ZMod.isUnit_iff_coprime 4 _).mpr
    ((hp.out.coprime_iff_not_dvd.mpr h4).symm.pow_right 4)
  have h4r : Reduced p (1/4:ℚ) (4:R p)⁻¹ := by
    refine ⟨1,4,h4,?_,?_⟩
    · norm_num
    · push_cast; rw [mul_comm, ZMod.mul_inv_of_unit _ h4u]
  refine ⟨(4:R p)⁻¹*u,?_⟩
  convert reduced_mul h4r H using 1
  · change X D₀ n m / (p:ℚ)^(2*r) = _
    simp only [n,Nat.cast_pow]; ring
  · ring
end Four.Tower.Centre

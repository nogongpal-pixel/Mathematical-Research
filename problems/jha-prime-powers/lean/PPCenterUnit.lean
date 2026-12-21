import PPCenter
import PPResidues
import Mathlib.FieldTheory.Finite.Basic

namespace Four.Tower.Centre
open Four.Tower.PrimePower Finset
variable {p : ℕ} [hp : Fact p.Prime]

def UnitOne (p : ℕ) (q : ℚ) := ∃ e : R p, Reduced p q (1+(p:R p)*e)

lemma reduced_one : Reduced p 1 1 := by
  refine ⟨1,1,hp.out.not_dvd_one,?_,?_⟩ <;> norm_num

lemma uone : UnitOne p 1 := ⟨0, by simpa using reduced_one (p:=p)⟩

lemma UnitOne.mul {x y : ℚ} (a : UnitOne p x) (b : UnitOne p y) : UnitOne p (x*y) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  refine ⟨u+v+p*u*v,?_⟩
  convert reduced_mul hu hv using 1
  ring

lemma UnitOne.pow {x : ℚ} (a : UnitOne p x) (n : ℕ) : UnitOne p (x^n) := by
  induction n with
  | zero => simpa using uone (p:=p)
  | succ n ih => simpa only [pow_succ] using ih.mul a

lemma UnitOne.inv {x : ℚ} (a : UnitOne p x) : UnitOne p x⁻¹ := by
  obtain ⟨e,n,d,hd,hr,hs⟩ := a
  have he : ¬ p ∣ n.natAbs := by
    intro hf
    have hz : (p:ℤ) ∣ n := by simpa only [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] using hf
    have eq := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 4≠0)) (ZMod p)) hs
    simp only [map_intCast,map_mul,map_add,map_one,map_natCast,ZMod.natCast_self,zero_mul,add_zero,one_mul] at eq
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz] at eq
    exact hd ((ZMod.natCast_eq_zero_iff _ _).mp eq.symm)
  have hx : n ≠ 0 := fun h => he (by simp [h])
  have hdn : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hd (h ▸ dvd_zero _))
  have hnq : (n:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hu : IsUnit (n : R p) := by
    apply isUnit_of_mul_isUnit_right (x:=(n.sign:R p))
    rw [← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.out.coprime_iff_not_dvd.mpr he).symm.pow_right 4)
  refine ⟨- e*(d:R p)*(n:R p)⁻¹, (n.sign*(d:ℤ)),n.natAbs,he,?_,?_⟩
  · have hnn : (n.natAbs:ℚ) = (n.sign:ℚ)*n := by
      rw [← Int.cast_mul, ← Int.cast_natCast, Int.sign_mul_self]
    rw [hnn, ← hr]
    have hx' : x ≠ 0 := by intro hh; rw [hh,zero_mul] at hr; exact hnq hr.symm
    push_cast
    field_simp
  · have hnn : (n.natAbs : R p) = (n.sign : R p)*(n:R p) := by
      rw [← Int.cast_mul, ← Int.cast_natCast, Int.sign_mul_self]
    push_cast
    rw [hnn]
    have hi := ZMod.mul_inv_of_unit _ hu
    linear_combination (norm := ring_nf) -(n.sign:R p)*hs + (n.sign:R p)*p*e*d*(hi)

lemma perturb {q : ℚ} (hq : q ≠ 0) (h : 1 ≤ padicValRat p q) : UnitOne p (1+q) := by
  obtain ⟨e,he⟩ := reduce_order (p:=p) (k:=1) hq h
  rw [pow_one] at he
  refine ⟨e,?_⟩
  rw [← he]
  exact Reduced.add hp.out reduced_one (reduce_nonneg (by omega))

lemma E_unit {r k : ℕ} (hk : k < p^r) {b : ℚ} (hb : b ≠ 0) (bv : padicValRat p b=0) :
    UnitOne p (E (b*(p:ℚ)^r) k) := by
  induction k with
  | zero => simpa [E] using uone (p:=p)
  | succ k ih =>
    rw [E_succ]
    apply (ih (by omega)).mul
    have qp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have kd : ((k:ℚ)+1) ≠ 0 := by positivity
    apply perturb (div_ne_zero (mul_ne_zero hb (pow_ne_zero _ qp)) kd)
    rw [padicValRat.div (mul_ne_zero hb (pow_ne_zero _ qp)) kd,
      padicValRat.mul hb (pow_ne_zero _ qp), bv, zero_add, padicValRat.pow qp,
      padicValRat.self hp.out.one_lt, mul_one, ← Nat.cast_succ, padicValRat.of_nat,
      ← Nat.factorization_def _ hp.out]
    have hh : (k+1).factorization p < r := by
      by_contra! g
      exact (not_lt_of_ge (Nat.le_of_dvd (by omega) ((hp.out.pow_dvd_iff_le_factorization (by omega : k+1≠0)).mpr g))) hk
    exact_mod_cast (show (1:ℤ) ≤ (r:ℤ)-((k+1).factorization p : ℕ) by omega)

lemma power_unit (r : ℕ) {a : ℕ} (ha : ¬p ∣ a) :
    UnitOne p ((a:ℚ)^(p^r-1)) := by
  have h0 : (a:ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h1 : (a:ZMod p)^(p^r-1)=1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos),one_mul,ZMod.pow_card_pow]
  have hz : (p:ℤ) ∣ (a:ℤ)^(p^r-1)-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa using sub_eq_zero.mpr h1
  obtain ⟨t,ht⟩ := hz
  refine ⟨(t:R p), (a:ℤ)^(p^r-1),1,hp.out.not_dvd_one,?_,?_⟩
  · push_cast; ring
  · have hx := congrArg (fun z : ℤ => (z:R p)) ht
    push_cast at hx ⊢
    linear_combination hx

/-- For every odd prime power in the theorem, the normalized center of row VII
has residue one modulo p. The witness also records its integrality at p. -/
theorem center7_unit (h5 : 5 < p) (r : ℕ) :
    UnitOne p (V L₀ (p^r) ((p^r)/2+1) / (p:ℚ)^(2*r)) := by
  let n := p^r
  let m := n/2
  have hn : 2*m+1=n := by
    have := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
    dsimp [m,n]; omega
  have he := center7 m
  dsimp only at he
  rw [show 2*m=n-1 by omega, show n-1+1=n by omega] at he
  change UnitOne p (V L₀ n (m+1) / (p:ℚ)^(2*r))
  rw [Nat.mul_comm 2 r, pow_mul, ← Nat.cast_pow]
  change UnitOne p (V L₀ n (m+1) / (n:ℚ)^2)
  rw [he]
  have ub : ¬p ∣ 256 := by
    rw [show 256 = 2^8 by decide]
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p) (hp.out.dvd_of_dvd_pow h)
  have pw := (power_unit r ub).inv
  have pf : UnitOne p ((1/256:ℚ)^(n-1)) := by simpa [one_div,inv_pow,n] using pw
  have er := E_unit (p:=p) (r:=r) (k:=n-1) (by omega) (b:=1) (by decide) (padicValRat.one)
  have sr := E_unit (p:=p) (r:=r) (k:=m) (by omega) (b:=-1) (by decide) (by rw [padicValRat.neg,padicValRat.one])
  have h2 : padicValRat p (2:ℚ)=0 := by
    change padicValRat p (2:ℕ)=0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))]
    rfl
  have tr := E_unit (p:=p) (r:=r) (k:=n-1) (by omega) (b:=(1/2)) (by norm_num)
    (by rw [padicValRat.div (by decide) (by decide),padicValRat.one,h2]; decide)
  simp only [one_mul, neg_one_mul] at er sr
  have hx : (1/2:ℚ)*(p:ℚ)^r = (n:ℚ)/2 := by simp [n]; ring
  rw [hx] at tr
  simpa only [n,Nat.cast_pow] using ((pf.mul (er.pow 3)).mul tr).mul sr

end Four.Tower.Centre

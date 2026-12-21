import PPLeading
import Mathlib.Algebra.Field.ZMod
namespace Four.Tower.PrimePower
open Four.Tower
variable {p : ℕ} [hp : Fact p.Prime]

theorem order_of_digit {q : ℚ} {a : ℕ} (ha : ¬p ∣ a)
    (h : ∃ e : R p, Reduced p q ((a : R p)+(p:R p)*e)) :
    q ≠ 0 ∧ padicValRat p q = 0 := by
  obtain ⟨e,n,d,hd,hq,he⟩ := h
  let f : R p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) _
  have hn : ¬(p:ℤ) ∣ n := by
    intro hpn
    have hh := congrArg f he
    simp only [map_intCast, map_mul, map_add, map_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at hh
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hpn] at hh
    have ha' := mt (ZMod.natCast_eq_zero_iff a p).mp ha
    have hd' := mt (ZMod.natCast_eq_zero_iff d p).mp hd
    exact mul_ne_zero ha' hd' hh.symm
  have hn' : n ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hq' : q ≠ 0 := by
    intro hz
    apply hn'
    exact_mod_cast (show (n:ℚ) = 0 by rw [←hq,hz,zero_mul])
  refine ⟨hq',?_⟩
  have hden : d ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  apply_fun padicValRat p at hq
  rw [padicValRat.mul hq' (Nat.cast_ne_zero.mpr hden), padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hd, padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd hn] at hq
  omega

theorem order_unnormalize {q : ℚ} {r a : ℕ} (ha : ¬p ∣ a)
    (h : ∃ e : R p, Reduced p (q/(p:ℚ)^(2*r)) ((a:R p)+(p:R p)*e)) :
    q ≠ 0 ∧ padicValRat p q = 2*r := by
  obtain ⟨hn,hv⟩ := order_of_digit ha h
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hn
  refine ⟨hq,?_⟩
  have hpn : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [padicValRat.div hq (pow_ne_zero _ hpn), padicValRat.pow hpn,
      padicValRat.self hp.out.one_lt, mul_one, Nat.cast_mul, Nat.cast_two] at hv
  omega

end Four.Tower.PrimePower

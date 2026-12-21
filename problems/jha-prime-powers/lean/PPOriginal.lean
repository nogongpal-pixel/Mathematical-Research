import PPPrimePower
import PPInstances

/-! Original (unnormalized) congruences in the rationals.
The witness describes a multiple of the modulus with denominator prime to p. -/
namespace Four.Tower.PrimePower
open Four.Tower
variable {p : ℕ} [hp : Fact p.Prime]

def Congruent (p k : ℕ) (x y : ℚ) : Prop :=
  ∃ (n : ℤ) (d : ℕ), ¬p ∣ d ∧ (x-y)*d = (p:ℚ)^k * n

theorem normalized_digit {q : ℚ} {r a : ℕ}
    (H : ∃ e : R p, Reduced p (q/(p:ℚ)^(2*r)) ((a:R p)+(p:R p)*e)) :
    Congruent p (2*r+1) q ((p:ℚ)^(2*r)*a) := by
  obtain ⟨e,n,d,hd,hq,he⟩ := H
  let f : R p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 4≠0)) _
  have hh := congrArg f he
  simp only [map_intCast,map_natCast,map_add,map_mul,ZMod.natCast_self,zero_mul,add_zero] at hh
  have hcast : ((n-(a:ℤ)*d : ℤ):ZMod p)=0 := by push_cast; rw [hh,sub_self]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hcast
  refine ⟨m,d,hd,?_⟩
  have h := congrArg (fun x:ℤ => (x:ℚ)) hm
  push_cast at h
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp at hq
  rw [pow_succ]
  linear_combination hq + (p:ℚ)^(2*r)*h

/-- The VII truncation of length p^r satisfies the asserted congruence through
the leading nonzero base-p digit. This is the modulus p^(2r+1). -/
theorem seven_mod_leading (h5 : 5 < p) (r : ℕ) :
    Congruent p (2*r+1) (total t7 (p^r)) ((p:ℚ)^(2*r)) := by
  simpa using normalized_digit (a:=1) (r:=r) (by simpa using seven_leading h5 r)

theorem normalized_four {q y : ℚ} {r : ℕ} {x : R p}
    (A : Reduced p (q/(p:ℚ)^(2*r)) x) (B : Reduced p y x) :
    Congruent p (2*r+4) q ((p:ℚ)^(2*r)*y) := by
  obtain ⟨m,d,hd,hm,hx⟩ := A
  obtain ⟨n,e,he,hn,hy⟩ := B
  have hcast : ((m*e-n*d : ℤ):R p)=0 := by push_cast; rw [hx,hy]; ring
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hcast
  refine ⟨z,d*e,fun h => (hp.out.dvd_mul.mp h).elim hd he,?_⟩
  have h := congrArg (fun x:ℤ => (x:ℚ)) hz
  push_cast at h ⊢
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp at hm
  rw [pow_add]
  linear_combination (e:ℚ)*hm - (p:ℚ)^(2*r)*d*hn + (p:ℚ)^(2*r)*h

end Four.Tower.PrimePower

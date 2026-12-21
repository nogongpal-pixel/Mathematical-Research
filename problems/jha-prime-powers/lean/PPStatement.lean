import PPOriginal
namespace Four.Tower.PrimePower
open Four.Tower
variable {p : ℕ} [hp : Fact p.Prime]

private theorem red_nat (a : ℕ) : Reduced p (a:ℚ) (a:R p) := by
  refine ⟨(a:ℤ),1,hp.out.not_dvd_one,?_,?_⟩ <;> push_cast <;> ring

omit hp in
private theorem red_neg {q : ℚ} {x : R p} (h : Reduced p q x) : Reduced p (-q) (-x) := by
  obtain ⟨n,d,hd,hn,hx⟩ := h
  refine ⟨-n,d,hd,?_,?_⟩ <;> push_cast <;> simp [hn, hx]

def bernoulliTerm (p : ℕ) : ℚ := 7/6 * (p:ℚ)^3 * bernoulli (p-3)

theorem correction_reduced (h5 : 5 < p) : Reduced p (bernoulliTerm p) (correction p) := by
  have h6 : ¬p ∣ 6 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 6) h
    have he : p=6 := by omega
    exact (by decide : ¬Nat.Prime 6) (he ▸ hp.out)
  have hu := (ZMod.isUnit_iff_coprime 6 (p^4)).2 ((hp.out.coprime_iff_not_dvd.mpr h6).symm.pow_right 4)
  have frac : Reduced p (7/6:ℚ) (7*(6:R p)⁻¹) := by
    refine ⟨7,6,h6,by norm_num,?_⟩
    push_cast
    have hu' : IsUnit (6:R p) := by exact_mod_cast hu
    rw [mul_assoc, mul_comm (6:R p)⁻¹, ZMod.mul_inv_of_unit _ hu', mul_one]
  have rp : Reduced p ((p:ℚ)^3) ((p:R p)^3) := by
    refine ⟨(p:ℤ)^3,1,hp.out.not_dvd_one,?_,?_⟩ <;> push_cast <;> ring
  exact reduced_mul (reduced_mul frac rp) (bernoulli_residue hp.out h5)

/-- The usual three unnormalized rational congruences follow from the
residue-ring formulation, with the actual Bernoulli number on the right. -/
theorem original_statement {r : ℕ} (h5 : 5 < p) (H : Conclusion p r (correction p)) :
    Congruent p (2*r+4) (total t7 (p^r)) ((p:ℚ)^(2*r)*(1-bernoulliTerm p)) ∧
    Congruent p (2*r+4) (total t8 (p^r)) ((p:ℚ)^(2*r)*(13-bernoulliTerm p)) ∧
    Congruent p (2*r+4) (total t9 (p^r)) ((p:ℚ)^(2*r)*(3+3*bernoulliTerm p)) := by
  have h := correction_reduced h5
  have c1 : Reduced p (1-bernoulliTerm p) (1-correction p) := by
    simpa [sub_eq_add_neg] using Reduced.add hp.out (red_nat (p:=p) 1) (red_neg h)
  have c8 : Reduced p (13-bernoulliTerm p) (13-correction p) := by
    simpa [sub_eq_add_neg] using Reduced.add hp.out (red_nat (p:=p) 13) (red_neg h)
  have c9 : Reduced p (3+3*bernoulliTerm p) (3+3*correction p) := by
    simpa using Reduced.add hp.out (red_nat (p:=p) 3) (reduced_mul (red_nat 3) h)
  exact ⟨normalized_four H.1 c1,normalized_four H.2.1 c8,normalized_four H.2.2 c9⟩

end Four.Tower.PrimePower

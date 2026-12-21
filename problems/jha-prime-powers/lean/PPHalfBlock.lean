import PPResidues
namespace Four.Tower.Centre
open Finset
def hsq (p m : ℕ) : R p := ∑ i ∈ range m, (((i:R p)+1)⁻¹)^2
private lemma nil4 (p : ℕ) : (p:R p)^4=0 := by
  rw [← Nat.cast_pow]; exact ZMod.natCast_self _

private lemma remove_shift (p : ℕ) (a j k : R p) (ha : IsUnit a) (hb : IsUnit ((p:R p)*j+a)) :
    (p:R p)^2*k*((p:R p)*j+a)⁻¹ = (p:R p)^2*k*(a⁻¹-(p:R p)*j*(a⁻¹)^2) := by
  apply hb.mul_right_cancel
  rw [mul_assoc, mul_comm (((p:R p)*j+a)⁻¹), ZMod.mul_inv_of_unit _ hb,mul_one]
  have e := ZMod.mul_inv_of_unit _ ha
  linear_combination (norm := ring_nf)
    -((p:R p)^2*k*(1-(p:R p)*j*a⁻¹))*e + k*j^2*(a⁻¹)^2*nil4 p

private lemma half_prod (p : ℕ) (hp : p.Prime) (j m : ℕ) (hm : m < p) (k : R p) :
    ∏ i ∈ range m, (1 + (p:R p)^2*k*((p:R p)*j+((i:R p)+1))⁻¹) =
      1 + (p:R p)^2*k*(harmonic p m-(p:R p)*j*hsq p m) := by
  induction m with
  | zero => simp [harmonic,hsq]
  | succ m ih =>
    have hu (d : ℕ) (hd : ¬p ∣ d) : IsUnit (d:R p) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hd).symm.pow_right _)
    have d : ¬p ∣ m+1 := Nat.not_dvd_of_pos_of_lt (by omega) hm
    have h0 : IsUnit ((m:R p)+1) := by simpa only [Nat.cast_succ] using hu (m+1) d
    have h1 : IsUnit ((p:R p)*j+((m:R p)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
        hu (p*j+(m+1)) (by rwa [Nat.dvd_add_right (dvd_mul_right p j)])
    rw [prod_range_succ,ih (by omega), remove_shift _ _ _ _ h0 h1]
    have hs : hsq p (m+1) = hsq p m + (((m:R p)+1)⁻¹)^2 := sum_range_succ _ _
    have hr : harmonic p (m+1) = harmonic p m + ((m:R p)+1)⁻¹ := sum_range_succ _ _
    rw [hr,hs]
    linear_combination (norm := ring_nf)
      k^2*(harmonic p m-(p:R p)*j*hsq p m)*(((m:R p)+1)⁻¹-(p:R p)*j*(((m:R p)+1)⁻¹)^2)*(nil4 p)

/-- The contribution from the final incomplete block in a centered product. -/
theorem half_block (p : ℕ) (hp : p.Prime) (j : ℕ) (k : R p)
    (hh : (p:R p)^2 ∣ harmonic p (p/2) + logApprox p)
    (hs : (p:R p) ∣ hsq p (p/2)) :
    ∏ i ∈ range (p/2), (1 + (p:R p)^2*k*((p:R p)*j+((i:R p)+1))⁻¹) =
      1-(p:R p)^2*k*logApprox p := by
  rw [half_prod _ hp _ _ (by have := hp.pos; omega)]
  obtain ⟨u,hu⟩ := hh
  obtain ⟨v,hv⟩ := hs
  rw [hv]
  linear_combination (norm := ring_nf)
    (p:R p)^2*k*hu + k*(u-j*v)*nil4 p

end Four.Tower.Centre

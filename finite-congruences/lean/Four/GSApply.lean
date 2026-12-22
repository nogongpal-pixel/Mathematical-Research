import Four.GSResidue
import Four.GSWeights

/-! Combine the two terminating identities and the local expansion, using
regular lifts of all summands. -/
namespace Four.GS
open Finset Reflection Reflection.Local Expansion Polynomial

variable {n d D M m l : ℕ} {r : ℤ}
variable {S U E : Type} [CommRing S] [CommRing U] [Algebra ℚ U] [Field E] [CharZero E]

lemma realize (a : Params d n D M m l r)
    (g : GasperData (q^d) (q^r) (q^n) ((q^n)⁻¹) (q^(D+1)) d D M m l)
    (ι : S →+* F) (π : S →+* U) (e : U →+* E)
    (hi : Function.Injective ι) (hs : ∀ t : S, e (π t) ≠ 0 → IsUnit t)
    (t : S) (ht : ι t = q) (h : IsPrimitiveRoot (e (π t)) n)
    {x : U} (hx : x^4 = 0) (hk : ∀ u : U, e u = 0 → x ∣ u) (hy : π t ^ n = Jet.exp3 x)
    {b : ℕ} (hb : b = M+1 ∨ b = n) :
    ∃ s : S, ι s = qSum d D r b ∧ π s = 0 := by
  let ρ := e.comp π
  have hz : IsPrimitiveRoot (ρ t) n := h
  have hQ := hz.pow_of_coprime d a.dn
  have hp (j : ℕ) (hj : 0 < j) (hj' : j < n) := hQ.pow_ne_one_of_pos_of_lt hj.ne' hj'
  have hR := Reflection.of_parameters a.low a.odd a.hL a.hD a.hM hQ.pow_eq_one hp
  have u := hs t (h.ne_zero (Nat.ne_of_gt (lt_trans Nat.zero_lt_one a.hn)))
  let A : S := (u.unit ^ r : Sˣ)
  have ha : ι A = q^r := (unit_zpow ι u r).trans (congrArg (· ^ r) ht)
  have hA : ρ A = ρ t ^ r := unit_zpow ρ u r
  obtain ⟨C, hc⟩ := inv_exists ρ hs (t := 1-t)
    (by simpa only [map_sub, map_one] using sub_ne_zero.mpr (hz.ne_one a.hn).symm)
  obtain ⟨B, hl⟩ := lower_den ρ hs hQ
  obtain ⟨N, hu⟩ := upper_den ρ hs a hz hA
  have hY : ρ (t^n) = 1 := (map_pow ρ t n).trans hz.pow_eq_one
  obtain ⟨v, hv⟩ := inv_exists ρ hs (t := t^n) (hY ▸ one_ne_zero)
  obtain ⟨T, hT⟩ := lifts ι ρ hs (A := A) (C := C) (D := D) hv hY a.hd a.small hp
  refine ⟨∑ k ∈ range b, W₀ t A C B d D k, weights ι ht ha hc hl
    (hb.elim (fun eq => eq.symm ▸ a.small) (fun eq => le_of_eq eq)), ?_⟩
  have hv' : ι v = (q^n)⁻¹ := eq_inv_of_mul_eq_one_right
    (by simpa only [map_mul, map_pow, ht, map_one] using congrArg ι hv)
  have hg : GasperData (ι t ^ d) (ι A) (ι (t^n)) (ι v) (q^(D+1)) d D M m l := by
    simpa only [ht, ha, hv', map_pow] using g
  have result := both_of_field ι π hi (B := fun j => π (B j)) (N := fun j => π (N j))
    hR a.hd hg hv ((map_pow π t n).trans hy) hx hk (map_pow e (π t) d)
    (hA.trans (residue_A a hz))
    (by simpa only [map_mul, map_sub, map_one] using congrArg π hc)
    (fun j hj => by simpa only [map_mul, map_sub, map_one, map_pow] using congrArg π (hl j hj))
    (fun j hj => by simpa only [map_mul, map_sub, map_one, map_pow] using congrArg π (hu j hj))
    hT
  simpa only [mapW] using
    (show (∑ k ∈ range b, W₀ (π t) (π A) (π C) (fun j => π (B j)) d D k) = 0 from
      hb.elim (fun h => h.symm ▸ result.1) (fun h => h.symm ▸ result.2))

lemma cleared (a : Params d n D M m l r)
    (g : GasperData (q^d) (q^r) (q^n) ((q^n)⁻¹) (q^(D+1)) d D M m l)
    (φ : ℚ[X] →+* U) (e : U →+* E) (he : ∀ t : U, e t ≠ 0 → IsUnit t)
    (h : IsPrimitiveRoot (e (φ X)) n)
    {x : U} (hx : x^4 = 0) (hk : ∀ u : U, e u = 0 → x ∣ u) (hy : φ X ^ n = Jet.exp3 x)
    {b : ℕ} (hb : b = M+1 ∨ b = n) :
    φ (qSum d D r b).num = 0 := by
  obtain ⟨s,hs,h0⟩ := realize a g (inj φ e) (project φ e he) e (inj_injective φ e)
    (unit_of_residue φ e he) (algebraMap ℚ[X] _ X) (inj_poly φ e X)
    (by simpa only [project_poly] using h) hx hk (by simpa only [project_poly] using hy) hb
  exact hs ▸ numerator φ e he s h0

end Four.GS

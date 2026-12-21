import PPDualHalf


namespace Four.Tower.DualApery
open Finset Four.Tower.Harmonic Four.Tower.PrimePower
variable {p : ℕ} [hp : Fact p.Prime]

/-- Cancellation by p at precisions that fit inside Z/p⁴. -/
theorem cancel_tower_prime {r : ℕ} (hr : r≤3) {x : R p} (h : (p:R p)^(r+1) ∣ (p:R p)*x) :
    (p:R p)^r ∣ x := by
  obtain ⟨a,ha⟩ := h
  let y := x-(p:R p)^r*a
  have hy : (p:R p)*y=0 := by dsimp [y];rw [pow_succ (p:R p) r] at ha;linear_combination ha
  have hd : p^4 ∣ p*y.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,hy]
  have hd₁ : p*p^3 ∣ p*y.val := (show p*p^3=p^4 by ring).dvd.trans hd
  have h3 := Nat.dvd_of_mul_dvd_mul_left hp.out.pos hd₁
  obtain ⟨b,hb⟩ := dvd_trans (pow_dvd_pow p hr) h3
  have he : y=(p:R p)^r*(b:R p) := by
    rw [←ZMod.natCast_zmod_val y,hb,Nat.cast_mul,Nat.cast_pow]
  exact ⟨a+b,by dsimp [y] at he;linear_combination he⟩

end Four.Tower.DualApery

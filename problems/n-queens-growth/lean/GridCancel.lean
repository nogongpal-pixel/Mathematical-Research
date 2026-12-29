import GridRate

namespace QueensGrid
open QueensGrowth QueensUpper QueensPerm

theorem entropy_mass {k N n r : Nat} (hs : 4*(4*k)+2-n = 12*k + r) :
    massPower n (4*k) (2*N) =
    ((2^k * N^(3*k))^N)^8 * (2^(16*k*N) * (2*N)^(r*(2*N))) := by
  unfold massPower
  rw [hs, Nat.add_mul, Nat.pow_add, Nat.mul_pow 2 N (12*k*(2*N)),
    ← Nat.pow_mul (2^k * _), Nat.mul_pow (2^k), ← Nat.pow_mul 2 k,
    ← Nat.pow_mul N, ← Nat.mul_assoc _ (2^(16*k*N))]
  have p : 12*k*(2*N) = k*(N*8) + 16*k*N := by
    rw [show 12*k*(2*N) = 24*(k*N) by rw [show 24=12*2 by decide]; ac_rfl,
        show k*(N*8) = 8*(k*N) by ac_rfl,Nat.mul_assoc 16 k N]
    omega
  have q : 12*k*(2*N) = 3*k*(N*8) := by rw [show 12 = 3*2*2 by decide, show 8=2*2*2 by decide]; ac_rfl
  rw [p, Nat.pow_add 2 (k*(N*8)) (16*k*N), ← q, p]
  ac_rfl

theorem strip {p N A B U E C D q t : Nat} (ht : 0 < t)
    (ha : A = (U^N)^8 * t) (hb : B = E^8 * t)
    (ineq : (A * C^(2*N))^p ≤ (2^k)^(2*N) * (B * D^(2*N) * q^(2*N))^p) :
    (((U^4 * C)^p)^N) ≤ (2^k * q^p)^N * ((D^p)^N * (E^4)^p) := by
  apply le_pow_cancel (d := 2) (by decide)
  apply Nat.le_of_mul_le_mul_right (c := t^p) _ (Nat.pow_pos ht)
  refine Nat.le_trans ?_ (Nat.le_trans ineq ?_)
  · rw [ha, Nat.mul_pow ((U^N)^8*t), Nat.mul_pow ((U^N)^8), Nat.mul_pow (U^4),
        Nat.mul_pow ((U^4)^p), Nat.mul_pow (((U^4)^p)^N),
        pow_flip (U^4) p N, pow_flip ((U^4)^N) p 2, pow_flip U 4 N,
        ← Nat.pow_mul (U^N), pow_flip C p N, pow_flip (C^N) p 2,
        ← Nat.pow_mul C, Nat.mul_comm N 2]
    exact Nat.le_of_eq (by ac_rfl)
  · rw [hb, Nat.mul_pow, Nat.mul_pow (E^8 * t), Nat.mul_pow (E^8), Nat.mul_pow (_^N),
        Nat.mul_pow (2^k), Nat.mul_pow ((2^k)^N),
        Nat.mul_pow ((D^p)^N), pow_flip (E^4), ← Nat.pow_mul E 4 2,
        pow_flip D p N, pow_flip (D^N) p 2, ← Nat.pow_mul D N 2,
        pow_flip q p N, pow_flip (q^N) p 2, ← Nat.pow_mul q N 2, ← Nat.pow_mul (2^k),
        Nat.mul_comm N 2]
    exact Nat.le_of_eq (by ac_rfl)

end QueensGrid

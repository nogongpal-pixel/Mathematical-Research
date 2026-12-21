import PPBalanceEightDef

namespace Four.Tower.PrimePower.Balance
open Centre Centered

/-- The row VIII positive summand after symmetrizing its two upper odd factors. -/
def pos8star (m s : ℕ) : ℚ :=
  rising (-(m:ℚ)) s * rising (1/2-5*height m) s * rising (3*height m) s /
    (rising (1-height m) s)^3

end Four.Tower.PrimePower.Balance

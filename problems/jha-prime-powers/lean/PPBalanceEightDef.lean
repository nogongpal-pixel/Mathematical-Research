import PPCenter
import PPEntries
namespace Four.Tower.PrimePower.Balance
open Centre Centered

/-- Balanced terminating replacement summand for row VIII. -/
def F8 (m s : ℕ) (v : ℚ) :=
    rising (-(m:ℚ)) s * rising (1/2-5*height m) s * rising (3*height m) s /
    (fac s*rising (1+v) s*rising (1-3*height m-v) s)

end Four.Tower.PrimePower.Balance

import PPEntries
import PPCenter

namespace Four.Tower.PrimePower.Balance
open Centered Centre
def F9 (m s : ℕ) (v : ℚ) := rising (-(m:ℚ)) s ^2 * rising (5*height m) s /
    (fac s * rising (1+v) s * rising (1+3*height m-v) s)
end Four.Tower.PrimePower.Balance

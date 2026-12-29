import VStep
import VInput
import FieldConversion

/-! The finite probability argument on the matching board is unconditional.
The initial energy and the ordinary board comparison are separate problems. -/
namespace QueensV
open QueensGreedy QueensGrowth QueensGrid

theorem vertex_theorem {c : Int} (hc : c=0 ∨ c=1) : VertexInput c :=
  vertex_input hc (free_step hc)

theorem tracking_theorem {c : Int} (hc : c=0 ∨ c=1) : Tracking c :=
  tracking_of_vertex (vertex_theorem hc)

theorem roots_of_approximation {c : Int} (hc : c=0 ∨ c=1) (init : Approximation c) :
    RootTests c (fun k => total (orderNat k c)) Below Above ∧
    RootTests c (fun k => total (orderNat k c) / 2^k) (halfTest Below) (halfTest Above) :=
  both_limits hc init (tracking_theorem hc) _
    (fun _ => (countsN_iff _ _).mpr rfl)

theorem rate_of_approximation {c : Int} (hc : c=0 ∨ c=1) (init : Approximation c)
    (ord : OrdinaryRoots Below Above) :
    SameRate (fun k => total (orderNat k c) ^ 4) (fun k => Q (orderNat k c)) :=
  compare_ordinary hc init (tracking_theorem hc) ord _
    (fun _ => (countsN_iff _ _).mpr rfl)

#print axioms vertex_theorem
#print axioms tracking_theorem
#print axioms roots_of_approximation
end QueensV

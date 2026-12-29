import Represent
import Bounds
import Construction

/-! Transport the previously proved simultaneous matching condition to either
board parity. No new finite witnesses or existence assumptions. -/
namespace QueensGrowth
open QueensGeometry QueensOrient

def liftPair (p : Nat × Nat) : Cell := ((p.1 : Int), (p.2 : Int))

theorem lift_valid {k : Nat} {p : Queens.Edge} (h : Queens.Valid k p) :
    Valid k (liftPair p) := by
  unfold Queens.Valid at h
  simp only [Valid, liftPair]
  omega

theorem lift_apart {k : Nat} {c : Int} (hc : c = 0 ∨ c = 1)
    {p q : Queens.Edge} (hp : Queens.Valid k p) (hq : Queens.Valid k q)
    (h : Queens.Compatible p q) : Apart c (liftPair p) (liftPair q) := by
  unfold Queens.Compatible at h
  unfold Queens.Valid at hp hq
  constructor
  · simp only [Primary, liftPair]; omega
  · simp only [Label, liftPair]
    rcases hc with rfl|rfl <;> intro d a b <;> omega

theorem of_realized {k M : Nat} {c : Int} (hc : c = 0 ∨ c = 1)
    (h : Queens.Realized k M) : 0 < (pairings k c).length := by
  obtain ⟨ps,len,all,pw⟩ := h
  have good : QueensCompletion.Pack k c (ps.map liftPair) := by
    constructor
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact lift_valid (all q hq).1
    · exact List.pairwise_map.mpr (pw.imp_of_mem (fun {p q} hp hq cp =>
        lift_apart hc (all p hp).1 (all q hq).1 cp))
  obtain ⟨qs,hqs,_⟩ := exists_repr (QueensCompletion.full good (by simp [len]))
  exact List.length_pos_of_mem (normal_iff.mp hqs)

#print axioms of_realized
end QueensGrowth

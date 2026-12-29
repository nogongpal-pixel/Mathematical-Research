import SwitchTest
import PrefixExpectation

/-! The conditional drift follows from a deterministic check on every
unstopped prefix. Only raw scores and the legal extensions are needed
to perform the check; the finite path law disappears from the test. -/

namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensAzuma QueensGrowth QueensWalk

private theorem scale_drift {D Z k C A g : Nat} {P V : Int}
    (pos : 0 < Z) (eq : P * (Z:Int) = (D:Int) * V)
    (test : (g:Int)*Z ≤ (k:Int)*V + (C:Int)*A*Z) :
    ((D*g : Nat):Int) ≤ (k:Int)*P + (C:Int)*((D*A : Nat):Int) := by
  rw [Int.ofNat_mul,Int.ofNat_mul]
  apply Int.le_of_mul_le_mul_left (a := (Z:Int)) _ (by omega)
  calc
    _ = (D:Int)*((g:Int)*Z) := by ac_rfl
    _ ≤ (D:Int)*((k:Int)*V + (C:Int)*A*Z) := Int.mul_le_mul_of_nonneg_left test (by omega)
    _ = (k:Int)*((D:Int)*V) + (Z:Int)*((C:Int)*((D:Int)*A)) := by rw [Int.mul_add]; ac_rfl
    _ = _ := by rw [← eq, Int.mul_add (Z:Int)]; ac_rfl

variable {k : Nat} {c : Int} {q : Nat → Cell → Nat} {stop : List Cell → Bool}
   {plan : Plan k}

theorem drift_of_local (hq : PositiveScore k q)
    (ok : ∀ p, stop p = false → Local k c q plan p) :
    Drift (boardLaw k c q stop hq).paths (boardLaw k c q stop hq).weight k c plan := by
  intro p hp len a ha ne fx fy i hi
  have ix : i < p.length := by omega
  have step := board_step hp (List.getElem?_eq_getElem ix)
  have legal : p[i] ∈ moves k c (p.take i) :=
    mem_boardMoves.mpr ⟨rfl,step.2⟩
  have actual : boardMoves k c stop (p.take i) = moves k c (p.take i) := by
    simp only [moves,boardMoves,step.1,Bool.false_eq_true,if_false]
  let Z := QueensChain.total (moves k c (p.take i)) (q (p.take i).length)
  have pos : 0 < Z := Nat.lt_of_lt_of_le (hq _ _ step.2.1) (QueensChain.term_le legal _)
  have localTest := ok _ step.1 a ha ne
    (fun _ h => fx _ (List.mem_of_mem_take h)) (fun _ h => fy _ (List.mem_of_mem_take h))
  have ilen : (p.take i).length = i := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have bound : (reward plan.early plan.gain i:Int) * Z ≤
      (k:Int) * scoreChange k c q a (p.take i) +
      (plan.C:Int) * count k c a i p * Z := by
    have r := congrArg (reward plan.early plan.gain) ilen
    rw [r,tally_eq] at localTest
    exact localTest
  apply scale_drift pos _ bound
  have predictionEq := prediction_rule (K := steps k) (r := boardRule k c q stop hq)
    hp hi (tally k c a)
  have change : changeAt (tally k c a) i = delta k c a i := by
    funext x
    simp only [changeAt,delta,count,tally_eq]
  dsimp only [boardRule,moveSum,moveChange] at predictionEq
  rw [change,actual] at predictionEq
  exact predictionEq

/-- Attach the check to an arbitrary independent early-stop monitor. -/
def monitored (k : Nat) (c : Int) (q : Nat → Cell → Nat) (plan : Plan k)
    (stop : List Cell → Bool) (p : List Cell) : Bool :=
  stop p || !checkLocal k c q plan p

theorem monitored_drift (hq : PositiveScore k q) (plan : Plan k) (stop : List Cell → Bool) :
    let W := boardLaw k c q (monitored k c q plan stop) hq
    Drift W.paths W.weight k c plan := by
  apply drift_of_local hq
  intro p h
  have t : checkLocal k c q plan p = true := by
    unfold monitored at h
    cases eq : checkLocal k c q plan p <;> simp [eq] at h ⊢
  exact (checkLocal_iff _ _ _ _ _).mp t

#print axioms drift_of_local
#print axioms monitored_drift
end QueensSwitch

import SwitchTest
import VertexBounds

/-! A switch is lost only when one of its four labels is occupied.
Charge losses to the corresponding label masses and count only the
forward orientation for the gain. -/
namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensAzuma QueensGrowth QueensWalk QueensChain
open QueensGreedy (labelScore)

variable {k C : Nat} {c : Int} {p S : List Cell} {a t : Cell} {w : Cell → Nat}

noncomputable def birth (k : Nat) (c : Int) (p : List Cell) (a e : Cell) : Nat :=
  if e ∈ switches k c a (p ++ [e]) ∧ e ∉ switches k c a p then 1 else 0

noncomputable def gone (k : Nat) (c : Int) (p : List Cell) (a e t : Cell) : Nat :=
  if t ∈ switches k c a (p ++ [e]) then 0 else 1

private theorem survivor_count (U V : List Cell) (e : Cell) (nd : U.Nodup) :
    U.length + (if e ∈ V ∧ e ∉ U then (1 : Nat) else 0) ≤
      V.length + total U (fun t => if t ∈ V then 0 else 1) := by
  let live := U.filter (fun t => decide (t ∈ V))
  have incl : ∀ t ∈ live, t ∈ V :=
    fun _ ht => of_decide_eq_true (List.mem_filter.mp ht).2
  have sum : U.length = live.length + total U (fun t => if t ∈ V then 0 else 1) := by
    unfold live
    clear incl nd
    induction U with
    | nil => rfl
    | cons x U ih =>
      by_cases hx : x ∈ V <;> simp [hx,ih] <;> omega
  split
  · rename_i good
    have fl : e ∉ live := fun he => good.2 (List.mem_filter.mp he).1
    have le := nodup_bound (List.nodup_cons.mpr ⟨fl,nd.filter _⟩) (ys:=V)
      (List.forall_mem_cons.mpr ⟨good.1,incl⟩)
    rw [List.length_cons] at le
    omega
  have le : live.length ≤ V.length := nodup_bound (nd.filter _) incl
  omega

theorem count_change (k : Nat) (c : Int) (p : List Cell) (a e : Cell) :
    (birth k c p a e:Int) ≤ tally k c a (p ++ [e]) - tally k c a p +
      (total (switches k c a p) (gone k c p a e) : Int) := by
  have h := survivor_count _ (switches k c a (p ++ [e])) e (switches_nd k c a p)
  rw [tally_eq,tally_eq]
  unfold birth gone
  omega

private theorem gone_bound (ht : t ∈ switches k c a p) (w : Cell → Nat) (e : Cell) :
    let A := (a.1 - t.1).natAbs
    let B := a.1 + t.1 - c
    let C := (a.2 - t.2).natAbs
    let D := a.2 + t.2 - c
    gone k c p a e t * w e ≤
      (if Label c e A then w e else 0) + (if Label c e B then w e else 0) +
      (if Label c e C then w e else 0) + (if Label c e D then w e else 0) := by
  dsimp only
  unfold gone
  split
  · simp
  rename_i absent
  rw [Nat.one_mul]
  split
  · omega
  rename_i ua
  split
  · omega
  rename_i ub
  split
  · omega
  rename_i uc
  split
  · omega
  rename_i ud
  exfalso
  apply absent
  obtain ⟨ht,old⟩ := mem_switches.mp ht
  obtain ⟨q,hq,rot⟩ := old.selected
  refine mem_switches.mpr ⟨ht,⟨⟨q,List.mem_append.mpr (.inl hq),rot⟩,old.separated,?_⟩⟩
  intro d hd b hb hit
  rcases List.mem_append.mp hb with prev|last
  · exact old.fresh d hd b prev hit
  obtain rfl := List.mem_singleton.mp last
  rcases hd with (rfl|rfl)|(rfl|rfl)
  · exact ua hit
  · exact ub hit
  · exact uc hit
  exact ud hit

theorem loss_per_switch (ht : t ∈ switches k c a p)
    (hits : ∀ d, 4*k*labelScore c S w d ≤ C * total S w) :
    k * total S (fun e => gone k c p a e t * w e) ≤ C * total S w := by
  have cover := total_le (xs := S) (fun e _ => gone_bound ht w e)
  rw [total_add,total_add,total_add] at cover
  have b := Nat.mul_le_mul_left (4*k) cover
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add,Nat.mul_assoc 4 k] at b
  unfold labelScore at hits
  have ha := hits (a.1-t.1).natAbs
  have hb := hits (a.1+t.1-c)
  have hc := hits (a.2-t.2).natAbs
  have hd := hits (a.2+t.2-c)
  omega

noncomputable def lostMass (k : Nat) (c : Int) (p : List Cell) (a : Cell)
    (S : List Cell) (w : Cell → Nat) :=
  total S fun e => total (switches k c a p) (gone k c p a e) * w e

noncomputable def birthMass (k : Nat) (c : Int) (p : List Cell) (a : Cell)
    (S : List Cell) (w : Cell → Nat) :=
  total S fun e => birth k c p a e * w e

theorem loss_control (hits : ∀ d, 4*k*labelScore c S w d ≤ C * total S w) (a : Cell) :
    k * lostMass k c p a S w ≤ C * (switches k c a p).length * total S w := by
  let U := switches k c a p
  let f := fun e t => gone k c p a e t * w e
  have eq : lostMass k c p a S w = total U (fun t => total S (fun e => f e t)) := by
    rw [← interchange S U f]
    unfold f lostMass U
    simp only [total_mul]
  rw [eq,Nat.mul_comm k,← total_mul]
  refine Nat.le_trans ?_ (Nat.le_of_eq
    (show total U (fun _ => C * total S w) = _ by rw [total_const]; unfold U; ac_rfl))
  apply total_le
  intro t ht
  rw [Nat.mul_comm]
  exact loss_per_switch ht hits

theorem local_of_birth {q : Nat → Cell → Nat} {plan : Plan k}
    (hits : ∀ d, 4*k*labelScore c (moves k c p) (q p.length) d ≤
      plan.C * total (moves k c p) (q p.length))
    (gain : ∀ a ∈ grid k, a.1 ≠ a.2 → Free p a.1 → Free p a.2 →
      reward plan.early plan.gain p.length * total (moves k c p) (q p.length) ≤
        k * birthMass k c p a (moves k c p) (q p.length)) :
    Local k c q plan p := by
  intro a ha ne fx fy
  let S := moves k c p
  let w := q p.length
  have cmp : (birthMass k c p a S w:Int) ≤ scoreChange k c q a p + (lostMass k c p a S w:Int) := by
    unfold birthMass lostMass scoreChange
    rw [← isum_cast,← isum_cast,← isum_add]
    apply isum_le
    intro e _
    rw [Int.ofNat_mul,Int.ofNat_mul, Int.mul_comm (q p.length e:Int), ← Int.add_mul]
    exact Int.mul_le_mul_of_nonneg_right (count_change k c p a e) (by omega)
  have lo := Int.ofNat_le.mpr (gain a ha ne fx fy)
  rw [Int.ofNat_mul,Int.ofNat_mul] at lo
  have hi := Int.ofNat_le.mpr (loss_control (p:=p) hits a)
  rw [Int.ofNat_mul,Int.ofNat_mul,Int.ofNat_mul plan.C] at hi
  rw [tally_eq]
  refine Int.le_trans lo ?_
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_left cmp (by omega)) ?_
  rw [Int.mul_add]
  exact Int.add_le_add (Int.le_refl _) hi

#print axioms local_of_birth
end QueensSwitch

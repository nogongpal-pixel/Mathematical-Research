import VertexBounds

/-!
# Executable guard on vertex hazards

On the current unmonitored set of free edges, check the upper
normalizer threshold and all four scores for each candidate. The
test uses additive tolerance 1/(2 k W^14) and never refers to the
mass of the resulting walk. A record update equips any input density
with exactly this monitor.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain
open QueensGrowth (steps width)

variable {k i : Nat} {c : Int} {f : Density k} {p : List Cell}

def tracking (f : Density k) (c : Int) (p : List Cell) : Bool :=
  let W := width k
  let S := boardMoves k c (fun _ => false) p
  !(decide (W^4 * coefficient f * Z f c p ≤ ceiling f c (W^4+1) p.length) &&
    S.all (fun e => decide (vertexCheck f c p.length (2*(k*W^14)) 1 S e)))

def tracked (f : Density k) (c : Int) : Density k := {f with monitor := tracking f c}

theorem tracked_monitor (f : Density k) (c : Int) :
    (tracked f c).monitor = tracking (tracked f c) c := rfl

theorem tracking_clear :
    tracking f c p = false ↔
    (width k)^4 * coefficient f * Z f c p ≤ ceiling f c ((width k)^4+1) p.length ∧
    ∀ e ∈ boardMoves k c (fun _ => false) p,
      vertexCheck f c p.length (2*(k*(width k)^14)) 1
        (boardMoves k c (fun _ => false) p) e := by
  simp [tracking,List.all_eq_true]

theorem monitor_clear (h : stop f c p = false) : f.monitor p = false := by
  simp [stop] at h
  exact h.1

theorem tracking_ready (guarded : ∀ p, f.monitor p = false → tracking f c p = false)
    (hp : p ∈ (law f c).paths) (hi : i < p.length) :
    ready f c ((width k)^4+1) ((width k)^4) i (p.take i) = true := by
  have ok := (board_step hp (List.getElem?_eq_getElem hi)).1
  have test := (tracking_clear.mp (guarded _ (monitor_clear ok))).1
  have len : (p.take i).length = i := by rw [List.length_take,Nat.min_eq_left (by omega)]
  refine ready_iff.mpr ⟨ok,?_⟩
  unfold Z at test
  rw [len] at test
  have eq : boardMoves k c (stop f c) (p.take i) =
      boardMoves k c (fun _ => false) (p.take i) := by simp [boardMoves,ok]
  rw [normal,eq]
  exact test

private theorem raise_hit {A M ε Z hit X Y : Nat} (pos : 0 < A) (est : M ≤ A*ε)
    (h : HitBound A 1 Z hit X Y) : HitBound M ε Z hit X Y := by
  unfold HitBound at h ⊢
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = hit * X * A * M := by ac_rfl
    _ ≤ Z * (Y*A + X*1) * M := Nat.mul_le_mul_right _ h
    _ = Z * ((Y*M)*A + X*M) := by
      rw [Nat.mul_assoc Z, Nat.add_mul, Nat.mul_one]
      ac_rfl
    _ ≤ Z * ((Y*M)*A + X*(A*ε)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ est) _)
    _ = _ := by rw [Nat.mul_assoc Z (Y*M+X*ε),Nat.add_mul]; ac_rfl

theorem raise_vertex {M A ε : Nat} {S : List Cell} {e : Cell} (pos : 0 < A)
    (est : M ≤ A*ε) (h : vertexCheck f c i A 1 S e) : vertexCheck f c i M ε S e :=
  ⟨raise_hit pos est h.1,raise_hit pos est h.2.1,
    raise_hit pos est h.2.2.1,raise_hit pos est h.2.2.2⟩

theorem tracking_vertices (hw : 4 ≤ width k) (hk : (width k)^20 ≤ k)
    (hm : k^2 ≤ (law f c).mass) (hs : Strict f c)
    (guarded : ∀ p, f.monitor p = false → tracking f c p = false) :
    VertexBounds f c ((width k)^4+1) ((width k)^4)
      (fun _ => (law f c).mass / (k*(width k)^12))
      (fun _ => (law f c).mass / (k*(width k)^14)) := by
  refine ⟨hs,fun _ hi => aggregate_error hw hk hm hi,?_⟩
  intro i hi e he p hp go op
  have ok := (ready_iff.mp go).1
  have move : e ∈ boardMoves k c (stop f c) (p.take i) :=
    mem_boardMoves.mpr ⟨ok,he,by simpa [freeAt,List.all_eq_true] using op⟩
  have len : (p.take i).length = i := by
    let r := boardRule k c (score f c) (stop f c) (score_pos f c)
    obtain ⟨x,_,eq,xe⟩ := (next_support (r:=r) (p:=p) (e:=e) hp hi).mp move
    have lt := (List.getElem?_eq_some_iff.mp xe).choose
    rw [← eq,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  have eq : boardMoves k c (stop f c) (p.take i) =
      boardMoves k c (fun _ => false) (p.take i) := by simp [boardMoves,ok]
  rw [eq] at move ⊢
  have test := (tracking_clear.mp (guarded _ (monitor_clear ok))).2 e move
  rw [len] at test
  have w : 0 < width k := by omega
  have pk : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos w) hk
  have t : 0 < k*(width k)^14 := Nat.mul_pos pk (Nat.pow_pos w)
  have big : k*(width k)^14 ≤ (law f c).mass := by
    rw [Nat.pow_two] at hm
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.pow_le_pow_right w (by decide)) hk)) hm
  exact raise_vertex (Nat.mul_pos (by decide) t) (floor_twice t big) test

#print axioms tracking_ready
#print axioms tracking_vertices
end QueensGreedy

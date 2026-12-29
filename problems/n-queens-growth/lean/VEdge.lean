import VFacts

/-! The rescaled edge summands have a common numerator at all times.
The equality of products also controls the increment of a surviving edge. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensChain QueensSwitch QueensWalk
open QueensGrowth (steps width)
variable {k i H M E : Nat} {f : Density k} {c : Int} {p : List Cell} {v : V} {e : Cell}

theorem level_le (hs : Strict f c) (v : V) : level f c v ≤ f.D := by
  unfold level
  split
  · exact Nat.le_of_lt (hs _)
  exact Nat.le_refl _

theorem r_min (hs : Strict f c) (v : V) : (k-i)*f.D ≤ r f c i v := by
  rw [r,Nat.sub_mul]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (level_le hs v)) _

theorem r_pos (hs : Strict f c) (lt : i < k) (v : V) : 0 < r f c i v :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (by omega) f.pos) (r_min hs v)

theorem r_level (hs : Strict f c) (v : V) : (k-i)*level f c v ≤ r f c i v :=
  Nat.le_trans (Nat.mul_le_mul_left _ (level_le hs v)) (r_min hs _)

theorem r_succ (f : Density k) (c : Int) (i : Nat) (v : V) :
    r f c (i+1) v = r f c i v - level f c v := by
  rw [r,r,Nat.succ_mul,Nat.sub_sub]

theorem X_hits (f : Density k) (c : Int) (M : Nat) (p : List Cell) (v : V) :
    X f c M p v = r f c p.length v * A f c M p.length *
      hits c (moves k c p) (score f c p.length) v := by
  rw [X,hits,Nat.mul_comm (_ * A _ _ _ _),← total_mul]
  apply total_eq
  intro e _
  split <;> simp only [t,Nat.zero_mul] <;> ac_rfl

theorem t_den (h : Clear f c M) (hi : i ≤ steps k) (he : e ∈ edges k) :
    (k-i)^2 * den f c i e * t f c M i e = k^3 * M * f.w e := by
  calc
    _ = (k-i)^2 * A f c M i * (den f c i e * score f c i e) := by unfold t; ac_rfl
    _ = (k-i)^2 * common f c i * A f c M i * f.w e := by rw [cleared f c i he]; ac_rfl
    _ = _ := by rw [h.exactA i hi]

theorem conservation (h : Clear f c M) (hs : Strict f c)
    (hi : i ≤ steps k) (lt : i < k) (he : e ∈ edges k) :
    t f c M i e * mult (verts c e) (r f c i) = k^3 * M * f.w e * f.D^2 := by
  have prod : mult (verts c e) (r f c i) = (k-i)^2 * den f c i e * f.D^2 := by
    simp only [verts,mult_cons,mult_nil,Nat.mul_one,r,level,Bool.false_eq_true,if_false,
      if_true,den,residual_exact f c hs lt,← Nat.sub_mul,Nat.pow_two]
    ac_rfl
  rw [prod,← t_den h hi he]
  ac_rfl

theorem erase_perm {α : Type} [BEq α] [LawfulBEq α] {a : α} {L : List α} (ha : a ∈ L) :
    L.Perm (a :: L.erase a) := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    by_cases eq : b = a
    · subst b; simp
    rw [List.erase_cons_tail (by simpa using eq)]
    exact ((ih ((List.mem_cons.mp ha).resolve_left (Ne.symm eq))).cons b).trans (List.Perm.swap a b _)

theorem scaled_update (h : Clear f c M) (hs : Strict f c)
    (hi : i < steps k) (rem : 2 ≤ k-i) (he : e ∈ edges k) (hv : v ∈ verts c e) :
    let U := (verts c e).erase v
    r f c (i+1) v * t f c M (i+1) e * mult U (fun u => r f c i u - level f c u) =
      r f c i v * t f c M i e * mult U (r f c i) := by
  have split (j : Nat) : mult (verts c e) (r f c j) =
      r f c j v * mult ((verts c e).erase v) (r f c j) := by
    have perm := erase_perm hv
    simpa only [mult,List.map_cons,QueensAMGM.prod_cons] using (QueensAMGM.prod_perm (perm.map (r f c j)))
  have a := conservation h hs (Nat.le_of_lt hi) (by omega) he
  have b := conservation h hs hi (by omega) he
  rw [split] at a b
  dsimp only
  have step : (fun u => r f c i u - level f c u) = r f c (i+1) :=
    funext fun u => (r_succ _ _ _ _).symm
  rw [step,Nat.mul_comm (r _ _ _ v),Nat.mul_assoc,b,
    Nat.mul_comm (r _ _ _ v),Nat.mul_assoc (t _ _ _ _ _),a]

end QueensV

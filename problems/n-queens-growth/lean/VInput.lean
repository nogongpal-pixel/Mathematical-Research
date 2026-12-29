import VStart

/-! From estimates at an uncovered vertex to the tracking hypotheses.
A change is zero as soon as a vertex is covered. On a live vertex
only the surveyed weight varies, so its initial target cancels from
the mean change as well as from each single jump. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensSwitch QueensChain QueensWalk
open QueensCompletion (Pack)
open QueensGrowth (steps width width_eventually)
open QueensTrack (Path Signal)
open QueensAzuma (isum isum_cast isum_sub)

variable {k H M : Nat} {c : Int} {f : Density k} {p : Path} {v : V}

theorem move_sum_live (f : Density k) (M : Nat) (h : live c p v) :
    moveSum (rawRule f c) (frozen f c M v) p =
      (total (moves k c p) (fun e => score f c p.length e * nextX f c M p v e) : Int) -
      ((Z f c p * X f c M p v : Nat) : Int) := by
  change isum (moves k c p) (fun e =>
    (score f c p.length e : Int) * moveChange (frozen f c M v) p e) = _
  simp only [change_live f M h,Int.mul_sub,← Int.ofNat_mul,isum_sub,isum_cast]
  rw [total_mul (moves k c p) (score f c p.length) (X f c M p v)]
  rfl

theorem move_sum_fixed (f : Density k) (M : Nat) (h : ¬live c p v) :
    moveSum (rawRule f c) (frozen f c M v) p = 0 := by
  change isum (moves k c p) (fun e =>
    (score f c p.length e : Int) * moveChange (frozen f c M v) p e) = _
  simp only [change_fixed f M h,Int.mul_zero]
  simpa [total_const] using isum_cast (moves k c p) (fun _ => 0)

private theorem close_abs {s t R B : Nat} (h : Close (s*R) (t*R) B) :
    ((s:Int)-t).natAbs * R ≤ B := by
  have le : (((s:Int)-t)*(R:Int)).natAbs ≤ B := by
    rw [Int.sub_mul,←Int.ofNat_mul,←Int.ofNat_mul]
    unfold Close at h
    omega
  simpa [Int.natAbs_mul] using le

theorem live_bound (bal : Balanced f c H) (cl : Clear f c M)
    (gate : 8*width k^16 * maxError (signals f c M) p ≤ M)
    (hv : v ∈ population k) (hl : live c p v) : X f c M p v ≤ 2*M := by
  have ok : level f c v ≤ f.D := by
    rcases v with ⟨b,j⟩
    cases b
    · exact Nat.le_refl f.D
    exact Nat.le_of_lt (bal.strict j)
  have pw : 0 < width k := by unfold width; omega
  have small : maxError (signals f c M) p ≤ M := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos pw))) gate
  apply Nat.le_of_mul_le_mul_right _ f.pos
  calc
    _ ≤ _ := (close_live cl hv hl).1
    _ ≤ M*f.D + M*f.D := Nat.add_le_add (Nat.mul_le_mul_left M ok)
      (Nat.mul_le_mul_right f.D small)
    _ = _ := by rw [Nat.two_mul,Nat.add_mul]

theorem one_step (hc : c=0 ∨ c=1) (hs : FreeStep c) (hH : 0 < H)
    (bal : Balanced f c H) (cl : Clear f c M) (size : width k ^ 2 ≤ k) :
    OneStep f c H M (signals f c M) := by
  intro p pack short oriented gate
  have sizeR : 2 ≤ k-p.length := by have := last_step size; omega
  have ve := vertex_estimate hc bal cl pack short oriented
  have all : ∀ x ∈ moves k c p, ∀ u ∈ verts c x,
      Close (X f c M p u * f.D) (M*level f c u) (maxError (signals f c M) p * f.D) :=
    fun _ hx _ hu => close_live cl (edge_population hc (moves_edge hx) hu)
      (move_live pack oriented hx hu)
  have controls := fun v (hv : v ∈ population k) (hl : live c p v) =>
    hs hH bal cl short sizeR hl gate ve all (live_bound bal cl gate hv hl)
  refine ⟨fun _ => ⟨_,ve⟩,?_,?_⟩
  · intro g hg e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    by_cases hl : live c p v
    · rw [change_live f M hl e]
      exact close_abs ((controls v hv hl).1 e he)
    simp [change_fixed f M hl e]
  · intro g hg
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
    by_cases hl : live c p v
    · rw [move_sum_live f M hl]
      exact close_abs (controls v hv hl).2
    simp [move_sum_fixed f M hl]

theorem vertex_input {c : Int} (hc : c=0 ∨ c=1) (hs : FreeStep c) : VertexInput c := by
  intro H hH
  obtain ⟨N,go⟩ := width_eventually 2
  refine ⟨N,?_⟩
  intro k hk f bal
  have size := go k hk
  have pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) (last_step size)
  obtain ⟨M,B,cl,pB,b⟩ := choose_scale f c size hH
  exact ⟨M,B,signals f c M,cl.pos,pB,b,signal_count f c M,start_signals bal cl pos b,
    one_step hc hs hH bal cl size⟩

#print axioms vertex_input
end QueensV

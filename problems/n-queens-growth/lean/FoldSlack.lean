import FoldBase

/-!
# The diagonal moment after folding and cropping

A folded diagonal label sees four signed lines. Jensen's inequality pays
for combining their slack. Increasing that combined slack by one costs at
most 16D, and the total increase is at most twice the mass omitted.
-/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain QueensUpper QueensMass QueensPadding

variable {k N D C : Nat} {X : Matrix} {c : Int}

private theorem self_pos (a : Nat) : 0 < a^a := by
  cases a with
  | zero => exact Nat.zero_lt_one
  | succ a => exact Nat.pow_pos (Nat.succ_pos _)

private theorem moment_step {n : Nat} (hi : n+1 ≤ 4*D) :
    (n+1)^(n+1) ≤ n^n * (16*D) := by
  have four : (n+1)^n ≤ n^n * 4 := by
    by_cases hn : n = 0
    · subst n; decide
    have h := euler_cross (a:=n) (b:=1) (by omega) (by decide)
    rw [Nat.one_pow,Nat.mul_one] at h
    exact h
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right _ four)
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))

private theorem moment_cost {a z : Nat} (le : a ≤ z) (bound : z ≤ 4*D) :
    z^z ≤ a^a * (16*D)^(z-a) := by
  induction le with
  | refl => simp
  | @step j hj ih =>
    rw [Nat.succ_sub hj,Nat.pow_succ (16*D),← Nat.mul_assoc]
    exact Nat.le_trans (moment_step bound) (Nat.mul_le_mul_right _ (ih (by omega)))

private def offsets (k : Nat) (a : Int) :=
  (indices (2*k)).map (fun d => d+a) ++ (indices (2*k)).map (fun d => -d+a)

private theorem offsets_nd (k : Nat) (a : Int) : (offsets k a).Nodup := by
  refine List.pairwise_append.mpr ⟨?_,?_,?_⟩
  · exact List.pairwise_map.mpr ((nd_indices _).imp (fun {_ _} h eq => h (by omega)))
  · exact List.pairwise_map.mpr ((nd_indices _).imp (fun {_ _} h eq => h (by omega)))
  · intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    have := mem_indices.mp hu
    have := mem_indices.mp hv
    omega

private theorem offsets_sub (size : 4*k+2 ≤ N) {a : Int} (ha : a=0 ∨ a=1) :
    ∀ d ∈ offsets k a, d ∈ band N := by
  intro d hd
  rw [band_mem]
  rcases List.mem_append.mp hd with hp|hp <;>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp <;>
    have := mem_indices.mp hi <;> omega

private def entry (D : Nat) (X : Matrix) (f : Cell → Int) (j : Int) :=
  remLine D X f j ^ remLine D X f j

private theorem pair_controls (h : Crop k N D C X c) {f : Cell → Int}
    (hf : f=plusLine ∨ f=diag) {a : Int} (ha : a=0 ∨ a=1) :
    total (indices (2*k)) (fun d => load X f (2*(d+a)) + load X f (2*(-d+a))) ≤ N*D ∧
    mult (indices (2*k)) (fun d => entry D X f (d+a) * entry D X f (-d+a)) ≤
      bandMoment N D X f := by
  have sub := offsets_sub h.size ha
  have nd := offsets_nd k a
  constructor
  · have full : total (band N) (fun j => load X f (2*j)) + N*D = 2*N*D := by
      rw [← band_mass h.ok hf,← total_add]
      refine Eq.trans (total_congr (g:=fun _ => D) ?_) ?_
      · intro j _
        apply Nat.add_sub_of_le
        rcases hf with rfl|rfl
        · exact h.ok.sum j
        exact h.ok.diff j
      rw [total_const,band_length]
    have bound := total_subset nd sub (fun j => load X f (2*j))
    rw [offsets,total_append,total_map,total_map,← total_add] at bound
    rw [Nat.mul_assoc 2 N D] at full
    exact Nat.le_trans bound (by omega)
  · have small : mult (offsets k a) (entry D X f) ≤ mult (band N) (entry D X f) := by
      rw [letter_product _ (band_nd _) _ _ sub]
      apply mult_mono
      intro j _
      rcases hits_le nd j with eq|eq
      · rw [eq,Nat.pow_zero]; exact self_pos _
      rw [eq,Nat.pow_one]; exact Nat.le_refl _
    rw [offsets,mult_append,mult_map,mult_map,← mult_mul] at small
    exact small

private theorem four_jensen (a b r s : Nat) :
    (a+b+(r+s))^(a+b+(r+s)) ≤ 4^(a+b+(r+s)) * (a^a*b^b * (r^r*s^s)) := by
  have j := entropy_with_zeros [a,b,r,s]
  simp [QueensGrowth.moment] at j
  rw [show a+b+(r+s) = a+(b+(r+s)) by omega]
  exact Nat.le_trans j (Nat.le_of_eq (by ac_rfl))

private def parts (D : Nat) (X : Matrix) (c d : Int) :=
  entry D X diag d * entry D X diag (-d) *
    (entry D X plusLine (d+(1-c)) * entry D X plusLine (-d+(1-c)))

private theorem split_bounds (h : Crop k N D C X c) :
    total (indices (2*k)) (diagSum X c) ≤ 2*(N*D) ∧
    mult (indices (2*k)) (parts D X c) ≤
      bandMoment N D X plusLine * bandMoment N D X diag := by
  have hc := h.hc
  have p := pair_controls h (f:=plusLine) (.inl rfl) (a:=1-c) (by omega)
  have q := pair_controls h (f:=diag) (.inr rfl) (a:=0) (.inl rfl)
  simp only [Int.add_zero] at q
  constructor
  · rw [Nat.two_mul (N*D)]
    unfold diagSum
    rw [total_add]
    exact Nat.add_le_add q.1 p.1
  unfold parts
  rw [mult_mul,Nat.mul_comm (bandMoment _ _ _ _)]
  exact Nat.mul_le_mul q.2 p.2

private theorem diag_bound (ok : Admissible N D X) (c d : Int) :
    diagSum X c d ≤ 4*D := by
  have := ok.diff d
  have := ok.diff (-d)
  have := ok.sum (d+(1-c))
  have := ok.sum (-d+(1-c))
  unfold diagSum
  omega

private theorem parts_bound (ok : Admissible N D X) (c d : Int) :
    (4*D-diagSum X c d)^(4*D-diagSum X c d) ≤
      4^(4*D-diagSum X c d) * parts D X c d := by
  have eq : 4*D-diagSum X c d = remLine D X diag d + remLine D X diag (-d) +
      (remLine D X plusLine (d+(1-c)) + remLine D X plusLine (-d+(1-c))) := by
    have := ok.diff d
    have := ok.diff (-d)
    have := ok.sum (d+(1-c))
    have := ok.sum (-d+(1-c))
    unfold diagSum remLine
    omega
  rw [eq]
  exact four_jensen _ _ _ _

private theorem one_folded (h : Crop k N D C X c) {d : Int}
    (le : use k X c d ≤ diagSum X c d) :
    (4*D-use k X c d)^(4*D-use k X c d) ≤
      4^(4*D-use k X c d) * parts D X c d * (16*D)^(diagSum X c d-use k X c d) := by
  have a := diag_bound h.ok c d
  have b := moment_cost (a:=4*D-diagSum X c d) (z:=4*D-use k X c d) (D:=D)
    (by omega) (by omega)
  rw [show 4*D-use k X c d-(4*D-diagSum X c d) = diagSum X c d-use k X c d by omega] at b
  refine Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_trans (parts_bound h.ok c d) ?_))
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem total_difference {I : List Int} {a b : Int → Nat} (le : ∀ d ∈ I, b d ≤ a d) :
    total I (fun d => a d-b d) + total I b = total I a := by
  rw [← total_add]
  exact total_congr (fun d hd => Nat.sub_add_cancel (le d hd))

private theorem raw_slack_core (h : Crop k N D C X c) (hd : 0 < D)
    (u : ∀ d ∈ indices (2*k), use k X c d ≤ diagSum X c d)
    (mass : total (indices (2*k)) (use k X c) = 2*S k X c) :
    rawSlack k D X c ≤ 4^(4*k*(4*D)-2*S k X c) *
      (bandMoment N D X plusLine * bandMoment N D X diag) * (16*D)^(2*(N*D-S k X c)) := by
  obtain ⟨ds,db⟩ := split_bounds h
  have raw := mult_mono (xs:=indices (2*k)) (fun d hd => one_folded h (u d hd))
  rw [mult_mul,mult_mul,mult_power,mult_power] at raw
  have z := total_difference (a:=fun _ => 4*D) (b:=use k X c)
    (fun d hd => Nat.le_trans (u d hd) (diag_bound h.ok c d))
  have e := total_difference u
  rw [mass,total_const,indices_length,show 2*(2*k) = 4*k by omega] at z
  rw [mass] at e
  exact Nat.le_trans raw (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_of_eq (by rw [← z,Nat.add_sub_cancel]))) db)
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The two distinct labels of every edge both lie in the index set. -/
theorem use_sum (hc : c=0 ∨ c=1) (k : Nat) (X : Matrix) :
    total (indices (2*k)) (use k X c) = 2*S k X c := by
  unfold use QueensGreedy.labelScore
  rw [interchange,S,Nat.mul_comm 2 (total _ _),← total_mul]
  apply total_congr
  intro e he
  have nd := QueensGreedy.labels_nodup hc he
  have covered := QueensGreedy.labels_sub hc he
  calc
    _ = total (indices (2*k)) (fun d => hits (QueensGreedy.edgeLabels c e) d * W X c e) := by
      apply total_congr
      intro d _
      by_cases hit : Label c e d
      · rw [if_pos hit,hits_eq nd ((QueensGreedy.labels_iff he).mpr hit),Nat.one_mul]
      rw [if_neg hit,no_hit (fun hd => hit ((QueensGreedy.labels_iff he).mp hd)),Nat.zero_mul]
    _ = _ := by
      rw [total_mul,total_hits_subset (nd_indices _) covered,Nat.mul_comm]
      rfl

theorem raw_slack (h : Crop k N D C X c) (hd : 0 < D)
    (u : ∀ d ∈ indices (2*k), use k X c d ≤ diagSum X c d) :
    rawSlack k D X c ≤ 4^(4*k*(4*D)-2*S k X c) *
      (bandMoment N D X plusLine * bandMoment N D X diag) * (16*D)^(2*(N*D-S k X c)) :=
  raw_slack_core h hd u (use_sum h.hc k X)

#print axioms raw_slack
end QueensFold

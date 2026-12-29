import GridDefs

/-!
# Exact normalization of an ordinary sparse fractional board

The entries have total mass nD. Each of the two signed slack vectors
has mass (2t + 1 − n)D. These identities hold for every admissible
board, without symmetry hypotheses.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding QueensUpper QueensAMGM
open QueensGrowth (moment)

def coordinates (n : Nat) : List Int :=
  (List.range n).map (fun i : Nat => 2*((i:Int)+1)-((n:Int)+1))

variable {n D t : Nat} {X : Matrix} {i : Int}

theorem coord_mem : i ∈ coordinates n ↔ AxisN n i := by
  simp only [coordinates,List.mem_map,List.mem_range,AxisN]
  constructor
  · rintro ⟨j,h,rfl⟩
    exact ⟨(j:Int)+1,by omega⟩
  · rintro ⟨j,h,g,rfl⟩
    exact ⟨(j-1).toNat,by omega⟩

theorem coord_nd (n : Nat) : (coordinates n).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun {_ _} ne h => ne (by omega)))

theorem positive_mem : i ∈ positiveLabels t ↔ 1 ≤ i ∧ i ≤ (t:Int) := by
  simp only [positiveLabels,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨(i-1).toNat,by omega⟩

theorem signed_mem : i ∈ signedLabels t ↔ -(t:Int) ≤ i ∧ i ≤ (t:Int) := by
  simp only [signedLabels,List.mem_append,List.mem_singleton,List.mem_map,positive_mem]
  constructor
  · rintro ((h|⟨x,h,rfl⟩)|h)
    · omega
    · change -(t:Int) ≤ -x ∧ -x ≤ (t:Int)
      omega
    · omega
  · intro h
    by_cases pos : 0 < i
    · exact .inl (.inl (by omega))
    by_cases eq : i=0
    · exact .inr eq
    exact .inl (.inr ⟨-i,by omega,Int.neg_neg _⟩)

theorem signed_length (t : Nat) : (signedLabels t).length = 2*t+1 := by
  simp only [signedLabels,positiveLabels,List.length_append,List.length_map,
    List.length_range,List.length_cons,List.length_nil]
  omega

theorem signed_nd (t : Nat) : (signedLabels t).Nodup := by
  have pos : (positiveLabels t).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun {_ _} ne h => ne (by omega)))
  have neg : ((positiveLabels t).map Int.neg).Nodup :=
    List.pairwise_map.mpr (pos.imp (fun {a b} ne h => ne (by change -a = -b at h; omega)))
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨pos,neg,?_⟩,by simp,?_⟩
  · intro x hx y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have := positive_mem.mp hx
    have := positive_mem.mp hz
    change x = -z at e
    omega
  · intro x hx y hy eq
    obtain rfl := List.mem_singleton.mp hy
    rcases List.mem_append.mp hx with h|h
    · have := positive_mem.mp h
      omega
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have := positive_mem.mp hz
    change -z = 0 at eq
    omega

private theorem collect (I : List Int) (f : Cell → Int) (index : Int → Int)
    (nd : I.Nodup) (inj : ∀ a b, index a = index b → a=b)
    (cover : ∀ p ∈ X, ∃ j ∈ I, f p.1 = index j) :
    total I (fun i => load X f (index i)) = total X Prod.snd := by
  unfold load
  rw [interchange]
  apply total_congr
  intro p hp
  obtain ⟨j,hj,eq⟩ := cover p hp
  calc
    _ = total I (fun i => indicator i j * p.2) := by
      apply total_congr
      intro i _
      by_cases h : i=j
      · simp [indicator,h,eq]
      have ne : index j ≠ index i := fun e => h (inj j i e).symm
      simp [indicator,eq,h,ne]
    _ = _ := by rw [total_mul,unique_hit nd hj,Nat.one_mul]

theorem cell_mass (ok : Admissible n D X) : (X.map Prod.snd).sum = n*D := by
  have h := collect (X := X) (coordinates n) Prod.fst id (coord_nd _) (fun _ _ eq => eq)
    (fun p hp => ⟨p.1.1,coord_mem.mpr (ok.inside p hp).1,rfl⟩)
  dsimp only [id] at h
  change total X Prod.snd = _
  rw [← h,total_congr (fun _ h => ok.rows _ (coord_mem.mp h)),total_const]
  simp [coordinates]

def slackList (t D : Nat) (X : Matrix) (f : Cell → Int) :=
  (signedLabels t).map (fun d => D - load X f (2*d))

theorem line_mass (ok : Admissible n D X) (lo : n-1 ≤ t) {f : Cell → Int}
    (hf : f = plusLine ∨ f = diag) :
    (slackList t D X f).sum = (2*t+1-n)*D := by
  have cover : ∀ p ∈ X, ∃ j ∈ signedLabels t, f p.1 = 2*j := by
    intro p hp
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ok.inside p hp
    rcases hf with rfl|rfl
    · exact ⟨i+j-((n:Int)+1),signed_mem.mpr (by omega),by unfold plusLine; omega⟩
    · exact ⟨i-j,signed_mem.mpr (by omega),by unfold diag; omega⟩
  have h := collect (signedLabels t) f (fun j => 2*j) (signed_nd _) (fun _ _ eq => by dsimp only at eq; omega) cover
  have plus : (slackList t D X f).sum + n*D = (2*t+1)*D := by
    rw [← cell_mass ok]
    change total _ (fun d => D - load X f (2*d)) + total X Prod.snd = _
    rw [← h,← total_add]
    refine Eq.trans (total_congr (g := fun _ => D) ?_) ?_
    · intro d _
      apply Nat.sub_add_cancel
      rcases hf with rfl|rfl
      · exact ok.sum d
      · exact ok.diff d
    · rw [total_const,signed_length]
  rw [Nat.sub_mul]
  omega

def values (t D : Nat) (X : Matrix) :=
  X.map Prod.snd ++ (slackList t D X plusLine ++ slackList t D X diag)

theorem grid_mass (ok : Admissible n D X) (lo : n-1 ≤ t) :
    (values t D X).sum = (4*t+2-n)*D := by
  rw [values,sum_append,sum_append,cell_mass ok,line_mass ok lo (.inl rfl),
    line_mass ok lo (.inr rfl),← Nat.add_mul,← Nat.add_mul]
  congr 1
  omega

theorem grid_moment (t D : Nat) (X : Matrix) : moment (values t D X) = gridMoment t D X := by
  unfold values gridMoment cellMoment slackMoment lineMoment slackList moment
  rw [List.map_append,List.map_append,prod_append,prod_append]

#print axioms grid_mass
end QueensGrid

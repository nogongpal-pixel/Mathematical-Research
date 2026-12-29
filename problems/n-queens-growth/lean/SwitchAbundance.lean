import BirthGrid

/-! For all early prefixes at least a quarter of k² distinct legal
moves give a new forward-oriented candidate, for each fixed pair. -/
namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensAzuma QueensGrowth QueensWalk QueensChain
open QueensGreedy (labelScore)

variable {k : Nat} {c : Int} {p : List Cell} {a e : Cell}

theorem early_move (par : c=0 ∨ c=1) (ha : a ∈ grid k)
    (he : e ∈ earlyEdges k c a p) :
    e ∈ moves k c p ∧ birth k c p a e = 1 := by
  obtain ⟨x,hx,more⟩ := List.mem_flatMap.mp he
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp more
  obtain ⟨px,ux,bx⟩ := allowed_mem hx
  obtain ⟨py,uy,by'⟩ := allowed_mem hy
  simp only [rejectX,List.mem_append,not_or] at bx
  simp only [rejectY,List.mem_append,not_or] at by'
  obtain ⟨_,xb,fx⟩ := avoid_blocked bx.1
  have fy := (avoid_blocked by'.1.1.1).2.2
  have ax := fun d h => avoid_forbidden par (show 1 ≤ x by omega) bx.2 (d:=d) h
  have byFree := fun d h => avoid_forbidden par (show 1 ≤ y by omega) by'.1.1.2 (d:=d) h
  have xyFree := fun d h => avoid_forbidden par (show 1 ≤ y by omega) by'.1.2 (d:=d) h
  have hb := (QueensOrient.mem_indices.mp (mem_grid.mp ha).2).1
  have xy : (x,y) ∈ edges k := mem_edges.mpr (by simp only [Valid]; omega)
  have legal : (x,y) ∈ moves k c p := by
    refine mem_boardMoves.mpr ⟨rfl,xy,?_⟩
    intro u hu
    constructor
    · rintro _ h (rfl|rfl)
      · exact fx _ hu h
      exact fy _ hu h
    · exact fun d hit use => xyFree d use u (List.mem_cons_of_mem _ hu) hit
  have fresh : (x,y) ∈ switches k c a (p ++ [(x,y)]) := by
    refine mem_switches.mpr ⟨mem_grid.mpr
      ⟨QueensOrient.mem_indices.mpr (by simp only; omega),
       QueensOrient.mem_indices.mpr (by simp only; omega)⟩,?_⟩
    refine ⟨⟨(x,y),by simp,.inl rfl⟩,?_,?_⟩
    · exact fun d u v => byFree d v _ List.mem_cons_self u
    intro d u v hv hit
    rcases List.mem_append.mp hv with prev|last
    · rcases u with u|u
      · exact ax d u v prev hit
      exact byFree d u v (List.mem_cons_of_mem _ prev) hit
    obtain rfl := List.mem_singleton.mp last
    rcases u with u|u
    · exact xyFree d hit _ List.mem_cons_self u
    exact avoid_cross par (by omega) hb xb by'.2 hit u
  have absent : (x,y) ∉ switches k c a p := by
    intro old
    obtain ⟨u,hu,rot⟩ := (mem_switches.mp old).2.selected
    exact fx u hu ((orient_primary rot).mp (.inl rfl))
  exact ⟨legal,if_pos ⟨fresh,absent⟩⟩

theorem early_abundance (par : c=0 ∨ c=1) (ha : a ∈ grid k)
    (early : 20*p.length + 26 ≤ k) :
    ∃ S : List Cell, S.Nodup ∧ ((k+1)/2)^2 ≤ S.length ∧
      ∀ e ∈ S, e ∈ moves k c p ∧ birth k c p a e = 1 :=
  ⟨_,early_nd k c a p,early_length early c a,fun _ h => early_move par ha h⟩

theorem birth_mass_lower (par : c=0 ∨ c=1) (ha : a ∈ grid k)
    (w : Cell → Nat) (v : Cell → Nat)
    (small : ∀ e ∈ moves k c p, v e ≤ w e) :
    total (earlyEdges k c a p) v ≤ birthMass k c p a (moves k c p) w := by
  refine Nat.le_trans ?_ (QueensMass.total_subset (early_nd k c a p)
    (fun _ h => (early_move par ha h).1) (fun e => birth k c p a e * w e))
  apply total_le
  intro e h
  have info := early_move par ha h
  rw [info.2,Nat.one_mul]
  exact small e info.1

#print axioms early_abundance
theorem local_of_regular {q : Nat → Cell → Nat} {plan : Plan k}
    (par : c=0 ∨ c=1)
    (hits : ∀ d, 4*k*labelScore c (moves k c p) (q p.length) d ≤
      plan.C * total (moves k c p) (q p.length))
    (early : p.length < plan.early → 20*p.length + 26 ≤ k)
    (floorBound : p.length < plan.early → ∀ e ∈ moves k c p,
      4*plan.gain*total (moves k c p) (q p.length) ≤ k^3*q p.length e) :
    Local k c q plan p := by
  apply local_of_birth hits
  intro a ha _ _ _
  unfold reward
  split
  · rename_i short
    let Z := total (moves k c p) (q p.length)
    let S := earlyEdges k c a p
    have many : k^2 ≤ S.length * 4 := by
      have le := Nat.pow_le_pow_left (show k ≤ (k+1)/2 * 2 by omega) 2
      rw [Nat.mul_pow] at le
      exact Nat.le_trans le (Nat.mul_le_mul_right _ (early_length (early short) c a))
    have bound : total S (fun _ => 4*plan.gain*Z) ≤
        total S (fun e => q p.length e * k^3) := by
      apply total_le
      intro e he
      rw [Nat.mul_comm (q p.length e)]
      exact floorBound short e (early_move par ha he).1
    rw [total_const,total_mul] at bound
    have charge := birth_mass_lower (p:=p) par ha (q p.length) (q p.length)
      (fun _ _ => Nat.le_refl _)
    apply Nat.le_of_mul_le_mul_left (c := k^2) _ (Nat.pow_pos plan.kp)
    calc
      _ ≤ S.length * 4 * (plan.gain*Z) := Nat.mul_le_mul_right _ many
      _ = S.length * (4*plan.gain*Z) := by ac_rfl
      _ ≤ _ := bound
      _ ≤ birthMass k c p a (moves k c p) (q p.length) * k^3 := Nat.mul_le_mul_right _ charge
      _ = _ := by rw [Nat.pow_succ k 2]; ac_rfl
  rw [Nat.zero_mul]
  exact Nat.zero_le _

#print axioms local_of_regular
end QueensSwitch

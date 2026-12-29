import CompletionStep

/-! Erasing one selected edge costs at most two possible orientations.
Each of the four newly occupied labels costs at most four candidates. -/

namespace QueensCompletion
open QueensGeometry QueensOrient

structure Candidates (c : Int) (M : List Cell) (a b : Int) (C : List Cell) : Prop where
  left : (C.map Prod.fst).Nodup
  right : (C.map Prod.snd).Nodup
  valid : ∀ t ∈ C, Candidate c M a b t

variable {k : Nat} {c a b d : Int} {M C D : List Cell}

theorem Candidates.sublist (hc : Candidates c M a b C) (sub : D.Sublist C) :
    Candidates c M a b D :=
  ⟨(sub.map _).nodup hc.left, (sub.map _).nodup hc.right,
     fun t h => hc.valid t (sub.subset h)⟩

private theorem discard (R : Cell → Prop) (xs : List Cell) :
    ∃ ys zs : List Cell, ys.Sublist xs ∧ zs.Sublist xs ∧
      (∀ t ∈ ys, ¬ R t) ∧ (∀ t ∈ zs, R t) ∧
      xs.length = ys.length + zs.length := by
  induction xs with
  | nil => exact ⟨[],[],.slnil,.slnil,by simp⟩
  | cons t xs ih =>
    obtain ⟨ys,zs,hy,hz,ay,az,len⟩ := ih
    by_cases bad : R t
    · refine ⟨ys,t::zs,hy.cons _,hz.cons₂ _,ay,?_,by simp [len,Nat.add_assoc]⟩
      intro u h
      exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ bad) (az u)
    refine ⟨t::ys,zs,hy.cons₂ _,hz.cons _,?_,az,?_⟩
    · intro u h
      exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ bad) (ay u)
    simp only [List.length_cons]
    omega

private theorem cut_removed (hc : Candidates c M a b C) (p : Cell) :
    ∃ D : List Cell, D.Sublist C ∧ (∀ t ∈ D, ¬Orients t p) ∧
      C.length ≤ D.length + 2 := by
  obtain ⟨D,F,hd,hf,ok,loss,len⟩ := discard (fun t => Orients t p) C
  refine ⟨D,hd,ok,?_⟩
  have le := nodup_bound (ys := [p.1,p.2]) (hc.sublist hf).left (by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    rcases loss t ht with rfl|rfl <;> simp)
  simp only [List.length_map, List.length_cons, List.length_nil] at le
  omega

private theorem label_incident {x y : Int} (h : Label c (x,y) d) :
    QueensLabels.Incident c x y d := by
  simp only [Label] at h
  unfold QueensLabels.Incident
  omega

private theorem cut_label (par : c = 0 ∨ c = 1)
    (hm : Pack k c M) (hc : Candidates c M a b C) (d : Int) :
    ∃ D : List Cell, D.Sublist C ∧ (∀ t ∈ D, ¬UsesEither c a b t d) ∧
      C.length ≤ D.length + 4 := by
  obtain ⟨D,F,hd,hf,ok,loss,len⟩ := discard (fun t => UsesEither c a b t d) C
  refine ⟨D,hd,ok,?_⟩
  have fc := hc.sublist hf
  have le := QueensLabels.at_most_four_switches par a b d F fc.left fc.right (by
    intro t ht
    have va := candidate_valid hm (fc.valid t ht)
    exact ⟨va.1,va.2.2.1,(loss t ht).imp label_incident label_incident⟩)
  omega

private theorem cut_edge (par : c = 0 ∨ c = 1)
    (hm : Pack k c M) (hc : Candidates c M a b C) (e : Cell) :
    ∃ D : List Cell, D.Sublist C ∧
      (∀ t ∈ D, ∀ l, UsesEither c a b t l → ¬ Label c e l) ∧
      C.length ≤ D.length + 8 := by
  obtain ⟨F,sf,gf,lf⟩ := cut_label par hm hc (e.1-e.2).natAbs
  obtain ⟨D,sd,gd,ld⟩ := cut_label par hm (hc.sublist sf) (e.1+e.2-c)
  refine ⟨D,sd.trans sf,?_,by omega⟩
  intro t ht l hl he
  rcases he with rfl|rfl
  · exact gf t (sd.subset ht) hl
  exact gd t ht hl

/-- A single switch destroys at most 18 candidates for any future pair. -/
theorem bounded_loss (par : c = 0 ∨ c = 1)
    (hm : Pack k c M) (hc : Candidates c M a b C) (p t : Cell) (u v : Int) :
    ∃ D : List Cell, D.Sublist C ∧ Candidates c (replaceOne M u v p t) a b D ∧
      C.length ≤ D.length + 18 := by
  obtain ⟨G,sg,gg,lg⟩ := cut_removed hc p
  obtain ⟨F,sf,gf,lf⟩ := cut_edge par hm (hc.sublist sg) (u,t.1)
  obtain ⟨D,sd,gd,ld⟩ := cut_edge par hm (hc.sublist (sf.trans sg)) (v,t.2)
  have sub := sd.trans (sf.trans sg)
  have dc := hc.sublist sub
  refine ⟨D,sub,⟨dc.left,dc.right,?_⟩,by omega⟩
  intro w hw
  have can := dc.valid w hw
  obtain ⟨q,hq,orient⟩ := can.selected
  have ne : q ≠ p := by
    intro eq
    subst q
    exact gg w (sf.subset (sd.subset hw)) orient
  have hq' := (List.mem_erase_of_ne ne).mpr hq
  refine ⟨⟨q,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'),orient⟩,can.separated,?_⟩
  intro l hl e he
  rcases List.mem_cons.mp he with rfl|he
  · exact gf w (sd.subset hw) l hl
  rcases List.mem_cons.mp he with rfl|he
  · exact gd w hw l hl
  exact can.fresh l hl e (List.mem_of_mem_erase he)

end QueensCompletion

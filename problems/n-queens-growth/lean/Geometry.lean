import GeometryDefs

/-!
# Symmetric boards and oriented distance matchings

The maps `select` and `place` are mutually inverse between complete
quarter-turn invariant boards and oriented matchings. Distinctness on
each row and on each line x - y = d implies distinctness on the other
two line families by rotation. There is a queen on every row.
-/

namespace QueensGeometry

def order (k : Nat) (c : Int) : Int := 4*(k : Int) + 1 - c

def Axis (k : Nat) (c x : Int) : Prop :=
  ∃ i : Int, 1 ≤ i ∧ i ≤ order k c ∧ x = 2*i - (order k c + 1)

def turn (a : Cell) : Cell := (a.2, -a.1)

abbrev row (a : Cell) : Int := a.1

abbrev diag (a : Cell) : Int := a.1 - a.2

abbrev UniqueLine (Q : Config) (f : Cell → Int) : Prop :=
  ∀ a b, Q a → Q b → f a = f b → a = b

structure Board (k : Nat) (c : Int) (Q : Config) : Prop where
  inside : ∀ a, Q a → Axis k c a.1 ∧ Axis k c a.2
  cover : ∀ x, Axis k c x → ∃ a, Q a ∧ a.1 = x
  closed : ∀ a, Q a → Q (turn a)
  rows : UniqueLine Q row
  diagonals : UniqueLine Q diag

def orbit (a b : Cell) : Prop :=
  b = a ∨ b = turn a ∨ b = turn (turn a) ∨ b = turn (turn (turn a))

def seed (c : Int) (p : Cell) : Cell := (2*p.1-c, 2*p.2-c)

/-- Take the positive-quadrant representatives and recover the distances. -/
def select (c : Int) (Q : Config) : Config :=
  fun p => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Q (seed c p)

/-- Complete each representative to its orbit. The center occurs only for odd order. -/
def place (c : Int) (P : Config) : Config :=
  fun a => (c = 0 ∧ a = (0, 0)) ∨ ∃ p, P p ∧ orbit (seed c p) a

variable {k : Nat} {c : Int} {Q P : Config} {p q a b : Cell} {i x : Int}

theorem Board.columns (h : Board k c Q) : UniqueLine Q (fun a => a.2) :=
  fun a b ha hb e => by
    have he := h.rows _ _ (h.closed a ha) (h.closed b hb) e
    simp only [turn, Prod.ext_iff] at he ⊢; omega

theorem Board.sums (h : Board k c Q) : UniqueLine Q (fun a => a.1 + a.2) :=
  fun a b ha hb e => by
    have he := h.diagonals _ _ (h.closed a ha) (h.closed b hb)
      (by simp only [turn, diag] at e ⊢; omega)
    simp only [turn, Prod.ext_iff] at he ⊢; omega

theorem Board.mem_orbit (h : Board k c Q) (ha : Q a) (ho : orbit a b) : Q b := by
  rcases ho with rfl|rfl|rfl|rfl
  · exact ha
  · exact h.closed a ha
  · exact h.closed _ (h.closed a ha)
  · exact h.closed _ (h.closed _ (h.closed a ha))

theorem Board.axis_zero (h : Board k c Q) (ha : Q a) (hx : a.1 = 0) : a.2 = 0 := by
  have he := h.rows _ _ ha (h.closed _ (h.closed _ ha)) (by simp [turn, row, hx])
  simp only [turn, Prod.ext_iff] at he
  omega

theorem axis_pos (hc : c = 0 ∨ c = 1) (h : Axis k c x) (hx : 0 < x) :
    ∃ i, 1 ≤ i ∧ i ≤ 2*(k:Int) ∧ x = 2*i - c := by
  obtain ⟨j, hj⟩ := h
  unfold order at hj
  exact ⟨(x+c)/2, by omega⟩

theorem axis_neg (h : Axis k c x) : Axis k c (-x) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨order k c + 1 - i, by omega⟩

theorem axis_mk (hc : c = 0 ∨ c = 1) (hi : 1 ≤ i) (hu : i ≤ 2*(k:Int)) :
    Axis k c (2*i-c) :=
  ⟨i + 2*(k:Int) + 1 - c, by unfold order; omega⟩

theorem axis_zero_iff (hc : c = 0 ∨ c = 1) : Axis k c 0 ↔ c = 0 := by
  constructor
  · rintro ⟨j,hj⟩
    unfold order at hj
    omega
  · intro h
    exact ⟨2*(k:Int) + 1, by unfold order; omega⟩

theorem Board.quadrant (h : Board k c Q) (hc : c = 0 ∨ c = 1) (ha : Q a)
    (hx : 0 < a.1) (hy : 0 < a.2) :
    ∃ p, select c Q p ∧ a = seed c p := by
  obtain ⟨i, hi, _, xi⟩ := axis_pos hc (h.inside _ ha).1 hx
  obtain ⟨j, hj, _, xj⟩ := axis_pos hc (h.inside _ ha).2 hy
  have e : a = seed c (i,j) := Prod.ext xi xj
  exact ⟨(i,j), ⟨hi,hj, e ▸ ha⟩, e⟩

theorem Board.center (h : Board k c Q) (hc : c = 0 ∨ c = 1) (he : c = 0) :
    Q (0,0) := by
  obtain ⟨u, hu, eu⟩ := h.cover 0 ((axis_zero_iff hc).mpr he)
  exact (show u = (0,0) from Prod.ext eu (h.axis_zero hu eu)) ▸ hu

theorem turn4 (a : Cell) : turn (turn (turn (turn a))) = a := by
  simp [turn]

/-- Every board is recovered from its unique positive-quadrant representatives. -/
theorem place_select (hc : c = 0 ∨ c = 1) (h : Board k c Q) :
    place c (select c Q) = Q := by
  funext a
  apply propext
  constructor
  · rintro (⟨e, rfl⟩|⟨p,hp,ho⟩)
    · exact h.center hc e
    · exact h.mem_orbit hp.2.2 ho
  · intro ha
    by_cases hx : a.1 = 0
    · have e : Axis k c 0 := hx ▸ (h.inside _ ha).1
      exact Or.inl ⟨(axis_zero_iff hc).mp e, Prod.ext hx (h.axis_zero ha hx)⟩
    have hy : a.2 ≠ 0 := by
      intro he
      have hzero := h.axis_zero (h.closed _ ha) he
      simp only [turn] at hzero
      omega
    right
    have t1 := h.closed _ ha
    have t2 := h.closed _ t1
    have t3 := h.closed _ t2
    by_cases posx : 0 < a.1 <;> by_cases posy : 0 < a.2
    · obtain ⟨p, hp, e⟩ := h.quadrant hc ha posx posy
      exact ⟨p, hp, Or.inl e⟩
    · obtain ⟨p, hp, e⟩ := h.quadrant hc t3 (by simp only [turn]; omega)
          (by simp only [turn]; omega)
      refine ⟨p, hp, Or.inr (Or.inl ?_)⟩
      rw [← e, turn4]
    · obtain ⟨p, hp, e⟩ := h.quadrant hc t1 posy (by simp only [turn]; omega)
      refine ⟨p, hp, Or.inr (Or.inr (Or.inr ?_))⟩
      rw [← e, turn4]
    · obtain ⟨p, hp, e⟩ := h.quadrant hc t2 (by simp only [turn]; omega)
          (by simp only [turn]; omega)
      refine ⟨p, hp, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [← e, turn4]

theorem selected_valid (hc : c = 0 ∨ c = 1) (h : Board k c Q)
    (hp : select c Q p) : Valid k p := by
  obtain ⟨h1,h2,ha⟩ := hp
  obtain ⟨_, h3⟩ := (h.inside _ ha).1
  obtain ⟨_, h4⟩ := (h.inside _ ha).2
  have ne : p.1 ≠ p.2 := by
    intro e
    have he := h.rows _ _ ha (h.closed _ ha) (by simp [row,seed,turn,e])
    simp only [seed, turn, Prod.ext_iff] at he
    omega
  simp only [seed, order, Valid] at h3 h4 ⊢
  omega

theorem orbit_closed (ho : orbit a b) : orbit a (turn b) := by
  rcases ho with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl (turn4 a)

theorem orbit_inter_left (ha : orbit p a) (hb : orbit q a) : orbit q p := by
  rcases ha with rfl|rfl|rfl|rfl
  · exact hb
  · simpa only [turn4] using orbit_closed (orbit_closed (orbit_closed hb))
  · simpa only [turn4] using orbit_closed (orbit_closed hb)
  · simpa only [turn4] using orbit_closed hb

theorem seed_injective (hc : c = 0 ∨ c = 1)
    (h1 : 1 ≤ p.1) (h2 : 1 ≤ p.2) (hq : Valid k q)
    (ho : orbit (seed c q) (seed c p)) : p = q := by
  simp only [orbit, turn, seed, Prod.ext_iff, Valid] at hq ho ⊢
  omega

theorem orbit_inter (hc : c = 0 ∨ c = 1) (hp : Valid k p) (hq : Valid k q)
    (ha : orbit (seed c p) a) (hb : orbit (seed c q) a) : p = q :=
  seed_injective hc hp.1 hp.2.2.1 hq (orbit_inter_left ha hb)

theorem orbit_primary (hc : c = 0 ∨ c = 1) (hp : Valid k p) (ha : orbit (seed c p) a) :
    a.1 ≠ 0 ∧ Primary p (((a.1.natAbs : Int) + c) / 2) := by
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [turn, seed, Valid, Primary] at hp ⊢ <;> omega

theorem orbit_primary_mem (hi : Primary p i) :
    ∃ a, orbit (seed c p) a ∧ row a = 2*i-c := by
  rcases hi with rfl|rfl
  · exact ⟨_, Or.inl rfl, rfl⟩
  · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩

theorem orbit_diag (hc : c = 0 ∨ c = 1) (hp : Valid k p) (ha : orbit (seed c p) a) :
    diag a ≠ 0 ∧ Label c p (((diag a).natAbs : Int) / 2) := by
  rcases ha with rfl|rfl|rfl|rfl <;> simp only [turn, seed, Valid, Label, diag] at hp ⊢ <;> omega

theorem orbit_diag_mem (hi : Label c p i) :
    ∃ a, orbit (seed c p) a ∧ diag a = 2*i := by
  rcases hi with hi|hi
  · by_cases e : p.1 ≤ p.2
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), by simp only [diag, turn, seed]; omega⟩
    · exact ⟨_, Or.inl rfl, by simp only [diag, turn, seed]; omega⟩
  · exact ⟨_, Or.inr (Or.inl rfl), by simp only [diag, turn, seed]; omega⟩

/-- Reading any legal board yields an oriented matching. -/
theorem select_matching (hc : c = 0 ∨ c = 1) (h : Board k c Q) :
    Matching k c (select c Q) := by
  have valid : ∀ p, select c Q p → Valid k p := fun _ hp => selected_valid hc h hp
  refine ⟨valid, ?_, ?_, ?_⟩
  · intro i hi hu
    obtain ⟨a, ha, ex⟩ := h.cover _ (axis_mk hc hi hu)
    rw [← place_select hc h] at ha
    rcases ha with ⟨_,rfl⟩|⟨p,hp,ho⟩
    · simp only at ex
      omega
    · have e : ((a.1.natAbs : Int) + c) / 2 = i := by omega
      exact ⟨p, hp, e ▸ (orbit_primary hc (valid _ hp) ho).2⟩
  · intro p q hp hq i ip iq
    obtain ⟨a, ha, ea⟩ := orbit_primary_mem (c := c) ip
    obtain ⟨b, hb, eb⟩ := orbit_primary_mem (c := c) iq
    have e := h.rows a b (h.mem_orbit hp.2.2 ha) (h.mem_orbit hq.2.2 hb)
      (ea.trans eb.symm)
    exact orbit_inter hc (valid p hp) (valid q hq) ha (e.symm ▸ hb)
  · intro p q hp hq i ip iq
    obtain ⟨a, ha, ea⟩ := orbit_diag_mem ip
    obtain ⟨b, hb, eb⟩ := orbit_diag_mem iq
    have e := h.diagonals a b (h.mem_orbit hp.2.2 ha) (h.mem_orbit hq.2.2 hb)
      (ea.trans eb.symm)
    exact orbit_inter hc (valid p hp) (valid q hq) ha (e.symm ▸ hb)

/-- No two distinct oriented matchings can give the same board. -/
theorem select_place (hc : c = 0 ∨ c = 1) (h : Matching k c P) :
    select c (place c P) = P := by
  funext p
  apply propext
  constructor
  · rintro ⟨i, j, (⟨_,e⟩|⟨q,hq,ho⟩)⟩
    · simp only [seed, Prod.ext_iff] at e
      omega
    · exact (seed_injective hc i j (h.bounds q hq) ho).symm ▸ hq
  · intro hp
    have v := h.bounds _ hp
    exact ⟨v.1,v.2.2.1,Or.inr ⟨p,hp,Or.inl rfl⟩⟩

theorem orbit_trans (ha : orbit p a) (hb : orbit p b) : orbit a b := by
  have e := orbit_inter_left ha (show orbit a a from Or.inl rfl)
  rcases hb with rfl|rfl|rfl|rfl
  · exact e
  · exact orbit_closed e
  · exact orbit_closed (orbit_closed e)
  · exact orbit_closed (orbit_closed (orbit_closed e))

theorem same_orbit_unique (hc : c = 0 ∨ c = 1)
    (hp : Valid k p) (ha : orbit (seed c p) a) (hb : orbit (seed c p) b)
    (e : row a = row b ∨ diag a = diag b) : a = b := by
  have diff := (orbit_diag hc hp ha).1
  have sum := (orbit_diag hc hp (orbit_closed ha)).1
  have x := (orbit_primary hc hp ha).1
  have y := (orbit_primary hc hp (orbit_closed ha)).1
  have ho := orbit_trans ha hb
  simp only [orbit, Prod.ext_iff, turn, diag, row] at diff sum x y ho e ⊢
  omega

theorem place_closed (h : place c P a) : place c P (turn a) := by
  rcases h with ⟨hc, rfl⟩ | ⟨p, hp, ho⟩
  · exact Or.inl ⟨hc, by simp [turn]⟩
  · exact Or.inr ⟨p,hp,orbit_closed ho⟩

theorem place_axis (hc : c = 0 ∨ c = 1) (h : Matching k c P) (ha : place c P a) :
    Axis k c a.1 := by
  rcases ha with ⟨e, rfl⟩ | ⟨p, hp, ho⟩
  · exact (axis_zero_iff hc).mpr e
  · have v := h.bounds p hp
    have hi := axis_mk hc v.1 v.2.1
    have hj := axis_mk hc v.2.2.1 v.2.2.2.1
    rcases ho with rfl | rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact axis_neg hi
    · exact axis_neg hj

theorem place_covered (hc : c = 0 ∨ c = 1) (h : Matching k c P) (hx : Axis k c x) :
    ∃ a, place c P a ∧ a.1 = x := by
  have pos : ∀ z, Axis k c z → 0 < z → ∃ a, place c P a ∧ a.1 = z := by
    intro z hz he
    obtain ⟨i, hi, hu, e⟩ := axis_pos hc hz he
    obtain ⟨p, hp, ha⟩ := h.cover i hi hu
    obtain ⟨a, ho, er⟩ := orbit_primary_mem (c:=c) ha
    exact ⟨a, Or.inr ⟨p,hp,ho⟩, er.trans e.symm⟩
  by_cases hz : x = 0
  · subst x
    exact ⟨(0,0),Or.inl ⟨(axis_zero_iff hc).mp hx,rfl⟩,rfl⟩
  by_cases hp : 0 < x
  · exact pos x hx hp
  obtain ⟨a, ha, e⟩ := pos (-x) (axis_neg hx) (by omega)
  exact ⟨_,place_closed (place_closed ha),by simp [turn,e]⟩

theorem place_unique (hc : c = 0 ∨ c = 1) (h : Matching k c P)
    (ha : place c P a) (hb : place c P b) (e : row a = row b ∨ diag a = diag b) : a = b := by
  rcases ha with ⟨_,rfl⟩ | ⟨p,hp,op⟩ <;> rcases hb with ⟨_,rfl⟩ | ⟨q,hq,oq⟩
  · rfl
  · have pr := (orbit_primary hc (h.bounds q hq) oq).1
    have ds := (orbit_diag hc (h.bounds q hq) oq).1
    simp only [diag, row] at ds e
    omega
  · have pr := (orbit_primary hc (h.bounds p hp) op).1
    have ds := (orbit_diag hc (h.bounds p hp) op).1
    simp only [diag, row] at ds e
    omega
  · have eq : p = q := by
      rcases e with er|ed
      · have ha' := (orbit_primary hc (h.bounds p hp) op).2
        have hb' := (orbit_primary hc (h.bounds q hq) oq).2
        unfold row at er
        rw [er] at ha'
        exact h.prim p q hp hq _ ha' hb'
      · have ha' := (orbit_diag hc (h.bounds p hp) op).2
        have hb' := (orbit_diag hc (h.bounds q hq) oq).2
        rw [ed] at ha'
        exact h.diag p q hp hq _ ha' hb'
    subst q
    exact same_orbit_unique hc (h.bounds p hp) op oq e

/-- Every oriented matching with disjoint diagonal labels yields a legal board. -/
theorem place_board (hc : c = 0 ∨ c = 1) (h : Matching k c P) : Board k c (place c P) :=
  ⟨fun _ ha => ⟨place_axis hc h ha, place_axis hc h (place_closed ha)⟩,
   fun _ hx => place_covered hc h hx,
   fun _ ha => place_closed ha,
   fun _ _ ha hb e => place_unique hc h ha hb (Or.inl e),
   fun _ _ ha hb e => place_unique hc h ha hb (Or.inr e)⟩

theorem correspondence (k : Nat) (hc : c = 0 ∨ c = 1) :
    (∀ Q, Board k c Q → Matching k c (select c Q) ∧ place c (select c Q) = Q) ∧
    (∀ P, Matching k c P → Board k c (place c P) ∧ select c (place c P) = P) :=
  ⟨fun _ h => ⟨select_matching hc h, place_select hc h⟩,
   fun _ h => ⟨place_board hc h, select_place hc h⟩⟩

#print axioms correspondence

end QueensGeometry

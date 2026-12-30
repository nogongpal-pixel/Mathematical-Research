import K3.ConeGeometry

/-! Finite upper envelopes on a source segment. Breakpoints are constructed
by choosing the first strictly steeper line to reach the current maximum.
This handles multiple simultaneous contacts without zero-length segments. -/

noncomputable section
open Finset
namespace K3.Cone.Lines

variable {β : Type} (s : Finset β) (p m : β → ℝ)

/-- Line i is a maximizer at parameter t. -/
def Upper (t : ℝ) (i : β) := ∀ j ∈ s, p j + t*m j ≤ p i + t*m i

def steep (i : β) := s.filter (fun j => m i < m j)

def Right (t : ℝ) (i : β) :=
  ∀ j ∈ s, m i < m j → p j + t*m j < p i + t*m i

theorem choose (hs : s.Nonempty) (t : ℝ) :
    ∃ i ∈ s, Upper s p m t i ∧ Right s p m t i := by
  classical
  let L (i : β) := p i + t*m i
  obtain ⟨a, ha, hm⟩ := s.exists_max_image L hs
  let T := s.filter (fun j => L j = L a)
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image m
    (show T.Nonempty from ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩)
  obtain ⟨his, he⟩ := mem_filter.mp hi
  refine ⟨i, his, fun j hj => (hm j hj).trans_eq he.symm, fun j hj h => ?_⟩
  exact lt_of_le_of_ne ((hm j hj).trans_eq he.symm)
    (fun e => h.not_ge (hmax j (mem_filter.mpr ⟨hj,e.trans he⟩)))

theorem next {t : ℝ} {i : β} (hi : Upper s p m t i)
    (hr : Right s p m t i) (ht : t < 1) (hn : ¬ Upper s p m 1 i) :
    ∃ b, t < b ∧ b < 1 ∧ Upper s p m b i ∧
      ∀ j ∈ s, Upper s p m b j → Right s p m b j → m i < m j := by
  classical
  unfold Upper at hn
  push Not at hn
  obtain ⟨a, ha, he⟩ := hn
  have hma : m i < m a := by
    by_contra! h
    linarith only [he, hi a ha, mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h)]
  let cross (j : β) := (p i - p j) / (m j - m i)
  obtain ⟨l, hl, hmin⟩ := (steep s m i).exists_min_image cross
    (show (steep s m i).Nonempty from ⟨a,mem_filter.mpr ⟨ha,hma⟩⟩)
  obtain ⟨hls, hml⟩ := mem_filter.mp hl
  let b := cross l
  have hb : t < b := (lt_div_iff₀ (sub_pos.mpr hml)).mpr (by linarith only [hr l hls hml])
  have hh : b < 1 := (hmin a (mem_filter.mpr ⟨ha,hma⟩)).trans_lt
    ((div_lt_iff₀ (sub_pos.mpr hma)).mpr (by linarith only [he]))
  have hub : Upper s p m b i := by
    intro j hj
    rcases le_or_gt (m j) (m i) with h | h
    · linarith only [hi j hj, mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr h)]
    · have hc : b * (m j - m i) ≤ p i - p j :=
        (le_div_iff₀ (sub_pos.mpr h)).mp (hmin j (mem_filter.mpr ⟨hj,h⟩))
      linarith only [hc]
  refine ⟨b,hb,hh,hub,fun j hj _ hright => ?_⟩
  by_contra! h
  have hz : b * (m l - m i) = p i - p l := div_mul_cancel₀ _ (sub_pos.mpr hml).ne'
  linarith only [hz, hub j hj, hright l hls (h.trans_lt hml)]



/-- Each selected line attains both endpoints of its interval.
The active slopes increase strictly between successive intervals. -/
structure Partition (t : ℝ) where
  n : ℕ
  positive : 0 < n
  u : ℕ → ℝ
  idx : ℕ → β
  first : u 0 = t
  last : u n = 1
  step : ∀ l < n, u l < u (l+1)
  mem : ∀ l < n, idx l ∈ s
  left : ∀ l < n, Upper s p m (u l) (idx l)
  right : ∀ l < n, Upper s p m (u (l+1)) (idx l)
  slopes : ∀ l, l+1 < n → m (idx l) < m (idx (l+1))

variable {s p m}

theorem grow (hs : s.Nonempty) (L : ℕ) {t : ℝ} {i : β}
    (ht : t < 1) (his : i ∈ s) (hi : Upper s p m t i) (hr : Right s p m t i)
    (hL : (steep s m i).card ≤ L) :
    ∃ P : Partition s p m t, P.idx 0 = i := by
  classical
  induction L using Nat.strong_induction_on generalizing i t with
  | h L ih =>
    by_cases hn : Upper s p m 1 i
    · exact ⟨{
        n := 1, positive := Nat.one_pos
        u := fun l => if l = 0 then t else 1
        idx := fun _ => i
        first := rfl
        last := rfl
        step := fun l hl => by have : l = 0 := by omega
                               subst l
                               exact ht
        mem := fun _ _ => his
        left := fun l hl => by have : l = 0 := by omega
                               subst l
                               exact hi
        right := fun l hl => by have : l = 0 := by omega
                                subst l
                                exact hn
        slopes := fun l hl => by omega }, rfl⟩
    obtain ⟨b,hb,hb1,hbi,hjump⟩ := next s p m hi hr ht hn
    obtain ⟨j,hjs,hj,hjr⟩ := choose s p m hs b
    have hlt := hjump j hjs hj hjr
    have hss : steep s m j ⊂ steep s m i := by
      constructor
      · intro z hz
        obtain ⟨h1,h2⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h1,hlt.trans h2⟩
      · intro e
        have h := mem_filter.mp (e (show j ∈ steep s m i from mem_filter.mpr ⟨hjs,hlt⟩))
        exact lt_irrefl _ h.2
    obtain ⟨Q,hq⟩ := ih (steep s m j).card ((card_lt_card hss).trans_le hL)
      hb1 hjs hj hjr le_rfl
    let u : ℕ → ℝ := fun n => Nat.casesOn n t Q.u
    let idx : ℕ → β := fun n => Nat.casesOn n i Q.idx
    refine ⟨{ n := Q.n+1, positive := Nat.succ_pos _
              u := u, idx := idx, first := rfl, last := Q.last
              step := ?_, mem := ?_, left := ?_, right := ?_, slopes := ?_ }, rfl⟩
    · rintro (_|l) hl
      · exact hb.trans_eq Q.first.symm
      · exact Q.step l (Nat.lt_of_succ_lt_succ hl)
    · rintro (_|l) hl
      · exact his
      · exact Q.mem l (Nat.lt_of_succ_lt_succ hl)
    · rintro (_|l) hl
      · exact hi
      · exact Q.left l (Nat.lt_of_succ_lt_succ hl)
    · rintro (_|l) hl
      · change Upper s p m (Q.u 0) i
        rw [Q.first]
        exact hbi
      · exact Q.right l (Nat.lt_of_succ_lt_succ hl)
    · rintro (_|l) hl
      · change m i < m (Q.idx 0)
        rw [hq]
        exact hlt
      · exact Q.slopes l (Nat.lt_of_succ_lt_succ hl)

theorem partition (s : Finset β) (p m : β → ℝ) (hs : s.Nonempty) :
    Nonempty (Partition s p m 0) := by
  obtain ⟨i,his,hi,hr⟩ := choose s p m hs 0
  exact (grow hs _ zero_lt_one his hi hr le_rfl).elim fun P _ => ⟨P⟩


theorem Partition.mono {t : ℝ} (P : Partition s p m t) :
    StrictMonoOn P.u (Set.Iic P.n) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Iic
  intro a _ _ h
  exact P.step _ h

theorem Partition.ascent {t : ℝ} (P : Partition s p m t) :
    StrictMonoOn (fun i => m (P.idx i)) (Set.Iio P.n) := by
  apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
  intro a _ _ h
  exact P.slopes _ h

end K3.Cone.Lines

namespace K3.Cone
variable {k : ℕ}

/-- Breakpoints of the actual envelope on the segment joining two sites.
The predicates on y can enforce a specified target facet. -/
structure Knots (i j : Point k) (F : Boundary → Prop) where
  n : ℕ
  pos : 0 < n
  u : ℕ → ℝ
  y : ℕ → Boundary
  first : u 0 = 0
  last : u n = 1
  step : ∀ l < n, u l < u (l+1)
  lo : ∀ l < n, 0 ≤ u l
  hi : ∀ l < n, u (l+1) ≤ 1
  face : ∀ l < n, F (y l)
  unique : ∀ a < n, ∀ b < n, projection i j (y a) = projection i j (y b) → a = b
  support : ∀ l < n, ∀ t, t = u l ∨ t = u (l+1) → ∀ w,
    Convergence.U k w - pairing (along i j t) w ≤
    Convergence.U k (y l) - pairing (along i j t) (y l)

theorem knots_of_finite_supports [NeZero k] (i j : Point k)
    {s : Finset Boundary} {F : Boundary → Prop}
    (hf : ∀ y ∈ s, F y) (hs : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ y ∈ s,
      Convergence.U k y = pairing (along i j t) y + Convergence.V k (along i j t)) :
    Nonempty (Knots i j F) := by
  let p := fun y : Boundary => Convergence.U k y - pairing (coord i) y
  let m := fun y : Boundary => -projection i j y
  have eq (y : Boundary) (t : ℝ) :
      p y + t * m y = Convergence.U k y - pairing (along i j t) y := by
    rw [pairing_along]
    unfold p m projection
    ring
  obtain ⟨x,hx,_⟩ := hs 0 le_rfl zero_le_one
  obtain ⟨P⟩ := Lines.partition s p m ⟨x,hx⟩
  have bounds (l : ℕ) (hl : l ≤ P.n) : 0 ≤ P.u l ∧ P.u l ≤ 1 := by
    refine ⟨P.first.symm.le.trans ?_, le_trans ?_ P.last.le⟩
    · exact P.mono.monotoneOn (Nat.zero_le P.n) hl (Nat.zero_le l)
    · exact P.mono.monotoneOn hl Set.self_mem_Iic hl
  refine ⟨{
    n := P.n, pos := P.positive, u := P.u, y := P.idx, first := P.first, last := P.last
    step := P.step, lo := fun l hl => (bounds l hl.le).1
    hi := fun l hl => (bounds (l+1) hl).2, face := fun l hl => hf _ (P.mem l hl)
    unique := ?_, support := ?_ }⟩
  · intro a ha b hb h
    exact P.ascent.injOn ha hb (congrArg Neg.neg h)
  · intro l hl t ht w
    have hb : 0 ≤ t ∧ t ≤ 1 := by
      rcases ht with rfl | rfl
      · exact bounds _ hl.le
      · exact bounds _ hl
    have hh : Lines.Upper s p m t (P.idx l) := by
      rcases ht with rfl | rfl
      · exact P.left l hl
      · exact P.right l hl
    obtain ⟨y,hy,hm⟩ := hs t hb.1 hb.2
    have ht' := hh y hy
    rw [eq,eq] at ht'
    linarith only [hm, ht', Convergence.feasible k (along i j t) w]

end K3.Cone


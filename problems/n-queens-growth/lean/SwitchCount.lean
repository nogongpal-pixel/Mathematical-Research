import Completion
import Orient

/-! A canonical candidate counter on *every* prefix of a path.
When an edge is appended, at most two new orientations are added.
The previous eighteen-loss bound also bounds this simpler operation. -/

namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion

noncomputable def switches (k : Nat) (c : Int) (a : Cell) (p : List Cell) : List Cell := by
  classical
  exact (grid k).filter (fun t => decide (Candidate c p a.1 a.2 t))

variable {k : Nat} {c : Int} {a t e : Cell} {p : List Cell}

theorem switches_nd (k : Nat) (c : Int) (a : Cell) (p : List Cell) :
    (switches k c a p).Nodup := (nd_grid k).filter _

theorem mem_switches : t ∈ switches k c a p ↔ t ∈ grid k ∧ Candidate c p a.1 a.2 t := by
  simp only [switches,List.mem_filter,decide_eq_true_eq]

private theorem projection {t u : Cell} (pack : Pack k c p) (ht : t ∈ switches k c a p)
    (hu : u ∈ switches k c a p) (eq : t.1 = u.1 ∨ t.2 = u.2) : t = u := by
  obtain ⟨b,hb,bt⟩ := (mem_switches.mp ht).2.selected
  obtain ⟨d,hd,du⟩ := (mem_switches.mp hu).2.selected
  have same : b = d := by
    apply Classical.byContradiction
    intro ne
    have diff := (edges_apart pack.apart hb hd ne).1
    rcases eq with e|e
    · exact diff t.1 ((orient_primary bt).mp (.inl rfl)) ((orient_primary du).mp (.inl e))
    exact diff t.2 ((orient_primary bt).mp (.inr rfl)) ((orient_primary du).mp (.inr e))
  subst d
  have ne := (pack.bounds b hb).2.2.2.2
  rcases bt with rfl|rfl <;> rcases du with rfl|rfl <;>
    simp only [Prod.fst_swap,Prod.snd_swap,Prod.ext_iff] at eq ⊢ <;> omega

theorem switch_candidates (pack : Pack k c p) (a : Cell) :
    Candidates c p a.1 a.2 (switches k c a p) := by
  have nd := switches_nd k c a p
  refine ⟨List.pairwise_map.mpr (nd.imp_of_mem ?_),List.pairwise_map.mpr (nd.imp_of_mem ?_),
    fun t ht => (mem_switches.mp ht).2⟩
  · exact fun {_ _} ht hu ne eq => ne (projection pack ht hu (.inl eq))
  exact fun {_ _} ht hu ne eq => ne (projection pack ht hu (.inr eq))

theorem switch_gain (k : Nat) (c : Int) (p : List Cell) (a e : Cell) :
    (switches k c a (p ++ [e])).length ≤ (switches k c a p).length + 2 := by
  have sub : ∀ t ∈ switches k c a (p ++ [e]), t ∈ switches k c a p ++ [e,e.swap] := by
    intro t ht
    obtain ⟨gridmem,cand⟩ := mem_switches.mp ht
    obtain ⟨b,hb,bt⟩ := cand.selected
    rcases List.mem_append.mp hb with hp|he
    · exact List.mem_append.mpr (.inl (mem_switches.mpr ⟨gridmem,⟨⟨b,hp,bt⟩,cand.separated,
        fun d hd q hq => cand.fresh d hd q (List.mem_append.mpr (.inl hq))⟩⟩))
    obtain rfl := List.mem_singleton.mp he
    exact List.mem_append.mpr (.inr (by simpa [Orients] using bt))
  simpa using nodup_bound (switches_nd k c a (p ++ [e])) sub

theorem switch_loss (par : c=0 ∨ c=1) (pack : Pack k c p) (a e : Cell) :
    (switches k c a p).length ≤ (switches k c a (p ++ [e])).length + 18 := by
  obtain ⟨D,sub,cand,lost⟩ :=
    bounded_loss par pack (switch_candidates pack a) e e.swap e.1 e.1
  have rem : ∀ b ∈ p ++ [e], b ∈ replaceOne p e.1 e.1 e e.swap := by
    intro b hb
    by_cases he : b = e
    · subst b
      simp [replaceOne]
    have bp : b ∈ p := (List.mem_append.mp hb).resolve_right fun m => he (List.mem_singleton.mp m)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((List.mem_erase_of_ne he).mpr bp))
  have le := nodup_bound (ys := switches k c a (p ++ [e]))
    ((switches_nd k c a p).sublist sub) (by
      intro t ht
      obtain ⟨g,old⟩ := mem_switches.mp (sub.subset ht)
      obtain ⟨b,hb,bt⟩ := old.selected
      exact mem_switches.mpr ⟨g,⟨⟨b,List.mem_append.mpr (.inl hb),bt⟩,old.separated,
        fun d hd b hb => (cand.valid t ht).fresh d hd b (rem b hb)⟩⟩)
  omega

noncomputable def count (k : Nat) (c : Int) (a : Cell) (i : Nat) (p : List Cell) : Nat :=
  (switches k c a (p.take i)).length

noncomputable def delta (k : Nat) (c : Int) (a : Cell) (i : Nat) (p : List Cell) : Int :=
  (count k c a (i+1) p : Int) - count k c a i p

theorem switch_jump (par : c=0 ∨ c=1) (pack : Pack k c p) (a : Cell) (i : Nat) :
    (delta k c a i p).natAbs ≤ 18 := by
  have init : Pack k c (p.take i) :=
    ⟨fun t ht => pack.bounds t (List.mem_of_mem_take ht),pack.apart.sublist (List.take_sublist _ _)⟩
  unfold delta count
  rw [List.take_succ]
  cases p[i]? with
  | none => simp
  | some b =>
    have add := switch_gain k c (p.take i) a b
    have drop := switch_loss par init a b
    change ((↑(switches k c a (p.take i ++ [b])).length:Int) - _).natAbs ≤ 18
    omega

#print axioms switch_jump
end QueensSwitch

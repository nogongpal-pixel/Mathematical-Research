import SwitchBirth

/-! Exclude an explicit list of forbidden first and second endpoints.
The first lies in [1,k], the second in [k+1,2k]. For fixed x, a
collision of a label of (x,y) and a label of (b,y) excludes at most
three further y, independently of the current prefix. -/
namespace QueensSwitch
open QueensGeometry QueensOrient QueensCompletion QueensPerm

def labelsOf (c : Int) (p : List Cell) : List Int :=
  p.flatMap fun e => [((e.1-e.2).natAbs:Int),e.1+e.2-c]

def forbidden (c u : Int) (ds : List Int) : List Int :=
  ds.flatMap (QueensLabels.partners c u)

def cross (c x b : Int) : List Int :=
  [(x+b)/2,(x-b+c)/2,(b-x+c)/2]

def blocked (a : Cell) (p : List Cell) := [a.1,a.2] ++ QueensCompletion.indices p

def rejectX (c : Int) (a : Cell) (p : List Cell) :=
  blocked a p ++ forbidden c a.1 (labelsOf c p)

def rejectY (c : Int) (a : Cell) (p : List Cell) (x : Int) :=
  let ds := labelsOf c ((a.1,x)::p)
  blocked a p ++ forbidden c a.2 ds ++ forbidden c x ds ++ cross c x a.2

def interval (k r : Nat) := (List.range k).map fun i : Nat => (r:Int) + i + 1

def allowed (k r : Nat) (bad : List Int) :=
  (interval k r).filter fun x => decide (x ∉ bad)

def earlyEdges (k : Nat) (c : Int) (a : Cell) (p : List Cell) :=
  (allowed k 0 (rejectX c a p)).flatMap fun x =>
    (allowed k k (rejectY c a p x)).map fun y => (x,y)

variable {k r : Nat} {c x y b u d : Int} {a e : Cell} {p : List Cell} {bad : List Int}

theorem labels_mem : d ∈ labelsOf c p ↔ ∃ e ∈ p, Label c e d := by
  simp [labelsOf,Label]

theorem avoid_forbidden (par : c=0 ∨ c=1) (hy : 1 ≤ y) (h : y ∉ forbidden c u (labelsOf c p))
    (use : Label c (u,y) d) : Unused c p d := by
  intro t ht hit
  apply h
  refine List.mem_flatMap.mpr ⟨d,labels_mem.mpr ⟨t,ht,hit⟩,QueensLabels.endpoint_mem par hy ?_⟩
  simp only [Label] at use
  unfold QueensLabels.Incident
  omega

theorem avoid_cross (par : c=0 ∨ c=1) (hx : 1 ≤ x) (hb : 1 ≤ b) (ne : x ≠ b)
    (h : y ∉ cross c x b) (u : Label c (x,y) d) (v : Label c (b,y) d) : False := by
  simp only [cross,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [Label] at u v
  omega

theorem avoid_blocked (h : x ∉ blocked a p) : x ≠ a.1 ∧ x ≠ a.2 ∧ Free p x := by
  refine ⟨fun u => h (by simp [blocked,u]),fun u => h (by simp [blocked,u]),?_⟩
  exact fun e he hit => h (List.mem_append.mpr (.inr (QueensCompletion.mem_indices.mpr ⟨e,he,hit⟩)))

theorem allowed_mem (h : x ∈ allowed k r bad) :
    (r:Int) < x ∧ x ≤ (r:Int) + k ∧ x ∉ bad := by
  obtain ⟨mem,ok⟩ := List.mem_filter.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp hi
  exact ⟨by omega,by omega,of_decide_eq_true ok⟩

theorem interval_nd (k r : Nat) : (interval k r).Nodup := by
  apply List.pairwise_map.mpr
  exact List.nodup_range.imp fun {_ _} ne eq => ne (by omega)

theorem allowed_nd (k r : Nat) (bad : List Int) : (allowed k r bad).Nodup :=
  (interval_nd k r).filter _

theorem allowed_length (k r : Nat) (bad : List Int) :
    k ≤ (allowed k r bad).length + bad.length := by
  let test := fun x => decide (x ∉ bad)
  have z := List.filter_append_perm test (interval k r)
  have b : ((interval k r).filter (fun x => !test x)).length ≤ bad.length := by
    refine nodup_bound ((interval_nd k r).filter _) (fun x hx => ?_)
    have := (List.mem_filter.mp hx).2
    simpa [test] using this
  have l : (interval k r).length = k := by simp [interval]
  have eq := z.length_eq
  rw [List.length_append,l] at eq
  change k ≤ ((interval k r).filter test).length + bad.length
  omega

theorem early_nd (k : Nat) (c : Int) (a : Cell) (p : List Cell) :
    (earlyEdges k c a p).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨fun _ _ => List.pairwise_map.mpr
    ((allowed_nd _ _ _).imp ?_), (allowed_nd _ _ _).imp ?_⟩
  · exact fun {_ _} ne eq => ne (Prod.mk.inj eq).2
  intro x y ne t ht u hu eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  exact ne (Prod.mk.inj eq).1

theorem reject_lengths (c : Int) (a : Cell) (p : List Cell) (x : Int) :
    (rejectX c a p).length = 6*p.length+2 ∧
    (rejectY c a p x).length = 10*p.length+13 := by
  have l (p : List Cell) : (labelsOf c p).length = 2*p.length :=
    flat_length _ (by intros; rfl)
  have f (v : Int) (ds : List Int) : (forbidden c v ds).length = 2*ds.length :=
    flat_length _ (by intros; rfl)
  simp only [rejectX,rejectY,blocked,cross,List.length_append,List.length_cons,List.length_nil,
    QueensCompletion.length_indices,l,f]
  omega

private theorem flat_min {α β : Type} (f : α → List β) (xs : List α) {m : Nat}
    (h : ∀ x, m ≤ (f x).length) : xs.length * m ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,List.flatMap_cons,List.length_append,Nat.add_comm]
    exact Nat.add_le_add (h x) ih

theorem early_length (early : 20*p.length + 26 ≤ k) (c : Int) (a : Cell) :
    ((k+1)/2)^2 ≤ (earlyEdges k c a p).length := by
  have xlen : (k+1)/2 ≤ (allowed k 0 (rejectX c a p)).length := by
    have h := allowed_length k 0 (rejectX c a p)
    rw [(reject_lengths c a p 0).1] at h
    omega
  rw [Nat.pow_two]
  refine Nat.le_trans (Nat.mul_le_mul_right _ xlen) (flat_min _ _ ?_)
  intro x
  rw [List.length_map]
  have h := allowed_length k k (rejectY c a p x)
  rw [(reject_lengths c a p x).2] at h
  omega

end QueensSwitch

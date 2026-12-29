import Orient
import CompletionBase

/-! A sharp finite comparison with unconstrained perfect pairings. The recursive
tree consumes the least remaining primary and chooses its partner, so every
pairing is reached without introducing a factor k! for the order of its pairs. -/
namespace QueensGrowth
open QueensGeometry QueensOrient

def oddProduct : Nat → Nat
  | 0 => 1
  | j+1 => (2*j+1) * oddProduct j

def raw : Nat → List Int → List (List Edge)
  | 0, _ => [[]]
  | _+1, [] => []
  | j+1, x::xs => xs.flatMap fun y => (raw j (xs.erase y)).map (List.cons (x,y))

theorem fiber_length {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (all : ∀ x ∈ xs, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => exact (Nat.zero_mul m).symm
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
      all x (by simp), ih (fun y h => all y (List.mem_cons_of_mem x h)), Nat.add_comm]

theorem length_raw (j : Nat) {xs : List Int} (sz : xs.length = 2*j) :
    (raw j xs).length = oddProduct j := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    cases xs with
    | nil => simp at sz; omega
    | cons x xs =>
      rw [raw, fiber_length _ _ (oddProduct j), oddProduct]
      · congr 1; simp only [List.length_cons] at sz; omega
      · intro y hy
        rw [List.length_map]
        exact ih (by rw [List.length_erase_of_mem hy]; simp only [List.length_cons] at sz; omega)

def Supported (xs : List Int) (ps : List Edge) :=
  ∀ i : Int, i ∈ xs ↔ ∃ p ∈ ps, Primary p i

private theorem head_min {a : Int} {xs : List Int} {p : Edge} {ps : List Edge}
    (hs : (a::xs).Pairwise (· < ·)) (sup : Supported (a::xs) (p::ps))
    (hl : ∀ q ∈ p::ps, q.1 < q.2) (lt : ∀ q ∈ ps, key p < key q) :
    a = p.1 ∧ p.2 ∈ xs := by
  have hp := hl p (by simp)
  have min : ∀ i ∈ a::xs, a ≤ i := by
    intro i hi
    exact (List.mem_cons.mp hi).elim (fun e => by omega)
      (fun h => Int.le_of_lt ((List.pairwise_cons.mp hs).1 i h))
  have lower := min p.1 ((sup _).mpr ⟨p, by simp, Or.inl rfl⟩)
  have upper : p.1 ≤ a := by
    obtain ⟨q, hq, hqa⟩ := (sup a).mp (by simp)
    have h := hl q hq
    unfold Primary at hqa
    rcases List.mem_cons.mp hq with e|hmem
    · subst q; omega
    · have l := lt q hmem
      unfold key at l
      omega
  exact ⟨by omega, (List.mem_cons.mp ((sup _).mpr ⟨p, by simp, Or.inr rfl⟩)).resolve_left
    (by omega)⟩

private theorem support_erase {xs : List Int} {p : Edge} {ps : List Edge} {c : Int}
    (nd : (p.1::xs).Nodup) (sup : Supported (p.1::xs) (p::ps)) (lt : ∀ q ∈ ps, Before c p q) :
    Supported (xs.erase p.2) ps := by
  intro i
  obtain ⟨hfresh,ht⟩ := List.nodup_cons.mp nd
  rw [ht.mem_erase_iff]
  constructor
  · rintro ⟨ne,hi⟩
    obtain ⟨q,hq,hqi⟩ := (sup i).mp (List.mem_cons_of_mem _ hi)
    rcases List.mem_cons.mp hq with rfl|hq
    · exact (hqi.elim (fun eq => hfresh (eq ▸ hi)) ne).elim
    · exact ⟨q,hq,hqi⟩
  · rintro ⟨q,hq,hqi⟩
    have no := fun hpi => (lt q hq).2.1 i hpi hqi
    exact ⟨fun eq => no (.inr eq), (List.mem_cons.mp ((sup _).mpr
      ⟨q,List.mem_cons_of_mem _ hq,hqi⟩)).resolve_left fun eq => no (.inl eq)⟩

theorem raw_mem {c : Int} {ps : List Edge} {xs : List Int}
    (hs : xs.Pairwise (· < ·)) (sup : Supported xs ps)
    (hl : ∀ q ∈ ps, q.1 < q.2) (hp : ps.Pairwise (Before c)) :
    ps ∈ raw ps.length xs := by
  induction ps generalizing xs with
  | nil => exact List.mem_cons_self
  | cons p ps ih =>
    cases xs with
    | nil => exact (List.not_mem_nil ((sup p.1).mpr ⟨p, by simp, .inl rfl⟩)).elim
    | cons a xs =>
      obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hp
      obtain ⟨rfl',hmem⟩ := head_min hs sup hl (fun q hq => (ha q hq).1)
      subst a
      have nd : (p.1::xs).Nodup := hs.imp (fun {_ _} h => Int.ne_of_lt h)
      have t := ih ((List.pairwise_cons.mp hs).2.erase p.2)
        (support_erase nd sup ha) (fun q h => hl q (List.mem_cons_of_mem p h)) ht
      rw [List.length_cons, raw]
      exact List.mem_flatMap.mpr ⟨p.2,hmem,List.mem_map.mpr ⟨ps,t,rfl⟩⟩

theorem pairing_bound (k : Nat) (c : Int) :
    (pairings k c).length ≤ oddProduct k := by
  have len : (indices k).length = 2*k := by simp [indices]
  rw [← length_raw k len]
  refine QueensCompletion.nodup_bound (nd_pairings k c) ?_
  intro ps hm
  obtain ⟨sz,all,pairs⟩ := mem_pairings.mp hm
  have m := QueensCompletion.full (M := ps) (k := k) (c := c)
    ⟨fun p hp => (all p hp).1, pairs.imp (fun {_ _} h => h.2)⟩ sz
  have rows : Supported (indices k) ps := by
    intro i
    rw [mem_indices]
    constructor
    · exact fun ⟨h1,h2⟩ => m.cover i h1 h2
    · rintro ⟨p,hp,hi⟩
      have h := (all p hp).1
      unfold Valid at h
      unfold Primary at hi
      omega
  have sorted : (indices k).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp (fun {a b} h => by
      change (a:Int) + 1 < (b:Int) + 1
      omega)
  have hh := raw_mem sorted rows (fun p hp => (all p hp).2) pairs
  rw [sz] at hh
  exact hh

theorem odd_le (k : Nat) : oddProduct k ≤ (2*k)^k := by
  induction k with
  | zero => simp [oddProduct]
  | succ n ih =>
    rw [oddProduct, Nat.pow_succ, Nat.mul_comm (2*n+1)]
    exact Nat.mul_le_mul (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) n)) (by omega)

theorem raw_upper (k : Nat) (c : Int) :
    (placements k c).length ≤ (4*k)^k := by
  rw [count_factor, show 4*k = 2*(2*k) by omega, Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (pairing_bound k c) (odd_le k))

#print axioms pairing_bound
#print axioms raw_upper
end QueensGrowth

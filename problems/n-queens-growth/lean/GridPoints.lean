import GridBand

/-!
# Filling all cells of a sparse grid

The point weight vanishes off the support. Passing to the full square
preserves every load, the mass, and the product moment.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding QueensUpper QueensAMGM

def point (X : Matrix) (p : Cell) : Nat :=
  total X (fun q => if q.1=p then q.2 else 0)

def squareCells (n : Nat) : List Cell :=
  (coordinates n).flatMap (fun i => (coordinates n).map (fun j => (i,j)))

def fullGrid (n : Nat) (w : Cell → Nat) : Matrix :=
  (squareCells n).map (fun p => (p,w p))

variable {n D : Nat} {X : Matrix} {p : Cell} {u : Nat} {w : Cell → Nat}

theorem square_mem : p ∈ squareCells n ↔ AxisN n p.1 ∧ AxisN n p.2 := by
  rcases p with ⟨i,j⟩
  simp [squareCells,coord_mem]

theorem square_nd (n : Nat) : (squareCells n).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    apply List.pairwise_map.mpr
    exact (coord_nd n).imp (fun {_ _} ne eq => ne (Prod.mk.inj eq).2)
  apply (coord_nd n).imp
  intro i j ne x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact ne (Prod.mk.inj eq).1

theorem mem_fullGrid : (p,u) ∈ fullGrid n w ↔ p ∈ squareCells n ∧ u=w p := by
  rw [fullGrid,List.mem_map]
  constructor
  · rintro ⟨r,hr,eq⟩
    obtain ⟨rfl,hu⟩ := Prod.mk.inj eq
    exact ⟨hr,hu.symm⟩
  rintro ⟨hp,rfl⟩
  exact ⟨p,hp,rfl⟩

theorem fullGrid_nd (n : Nat) (w : Cell → Nat) : ((fullGrid n w).map Prod.fst).Nodup := by
  rw [fullGrid,List.map_map]
  change ((squareCells n).map id).Nodup
  rw [List.map_id]
  exact square_nd _

theorem point_zero (h : p ∉ X.map Prod.fst) : point X p = 0 := by
  refine Eq.trans (total_congr (g:=fun _ => 0) ?_) (by rw [total_const,Nat.mul_zero])
  exact fun q hq => if_neg (fun eq => h (List.mem_map.mpr ⟨q,hq,eq⟩))

private theorem point_unique (nd : (X.map Prod.fst).Nodup) (h : (p,u) ∈ X) :
    point X p = u := by
  induction X with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons q xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [point,total_cons]
    rcases List.mem_cons.mp h with eq|mem
    · subst q
      rw [if_pos rfl,show total xs _ = 0 from point_zero fresh,Nat.add_zero]
    have ne : q.1 ≠ p := fun eq => fresh (List.mem_map.mpr ⟨(p,u),mem,eq.symm⟩)
    rw [if_neg ne,Nat.zero_add]
    exact ih tail mem

theorem point_of_mem (hX : Admissible n D X) (h : (p,u) ∈ X) : point X p = u :=
  point_unique hX.nodup h

theorem point_le (hX : Admissible n D X) (p : Cell) : point X p ≤ D := by
  by_cases h : p ∈ X.map Prod.fst
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [← hX.rows q.1.1 (hX.inside q hq).1]
    apply total_le
    intro r _
    by_cases he : r.1=q.1
    · simp [he]
    simp [he]
  rw [point_zero h]
  exact Nat.zero_le _

theorem point_fullGrid (hp : p ∈ squareCells n) (w : Cell → Nat) :
    point (fullGrid n w) p = w p :=
  point_unique (fullGrid_nd n w) (mem_fullGrid.mpr ⟨hp,rfl⟩)

private theorem pad {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup) (ny : ys.Nodup)
    (sub : ∀ p ∈ xs, p ∈ ys) :
    ∃ zs : List α, ys.Perm (xs ++ zs) ∧ ∀ p ∈ zs, p ∉ xs := by
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _,fun _ _ => List.not_mem_nil⟩
  | cons p xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have ph := sub p List.mem_cons_self
    have small : ∀ q ∈ xs, q ∈ ys.erase p := by
      intro q hq
      have ne : q ≠ p := fun e => fresh (e ▸ hq)
      exact (List.mem_erase_of_ne ne).mpr (sub q (List.mem_cons_of_mem _ hq))
    obtain ⟨zs,perm,off⟩ := ih tail (ny.erase p) small
    refine ⟨zs,(List.perm_cons_erase ph).trans (perm.cons p),?_⟩
    intro q hq h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ny.not_mem_erase (perm.mem_iff.mpr (List.mem_append.mpr (.inr hq)))
    exact off q hq mem

private theorem pad_square (hX : Admissible n D X) :
    ∃ zs : List Cell, (squareCells n).Perm (X.map Prod.fst ++ zs) ∧
      ∀ p ∈ zs, point X p = 0 := by
  have sub : ∀ q ∈ X.map Prod.fst, q ∈ squareCells n := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact square_mem.mpr (hX.inside r hr)
  obtain ⟨zs,perm,off⟩ := pad hX.nodup (square_nd n) sub
  exact ⟨zs,perm,fun p h => point_zero (off p h)⟩

theorem full_total (hX : Admissible n D X) (g : Cell → Nat → Nat)
    (hz : ∀ p, g p 0 = 0) :
    total (squareCells n) (fun p => g p (point X p)) = total X (fun q => g q.1 q.2) := by
  obtain ⟨zs,perm,off⟩ := pad_square hX
  have eq : total (squareCells n) (fun p => g p (point X p)) =
      total (X.map Prod.fst ++ zs) (fun p => g p (point X p)) := sum_perm (perm.map _)
  have z : total zs (fun p => g p (point X p)) = 0 := by
    rw [total_congr (g:=fun _ => 0) (fun p hp => by rw [off p hp,hz]),total_const,Nat.mul_zero]
  rw [eq,total_append,z,Nat.add_zero,total_map]
  exact total_congr fun _ h => congrArg _ (point_of_mem hX h)

theorem full_sum (hX : Admissible n D X) : total (squareCells n) (point X) = n*D :=
  (full_total hX (fun _ x => x) (fun _ => rfl)).trans (cell_mass hX)

theorem full_load (hX : Admissible n D X) (f : Cell → Int) (d : Int) :
    total (squareCells n) (fun p => if f p = d then point X p else 0) = load X f d :=
  full_total hX (fun p x => if f p = d then x else 0) (fun _ => by simp)

theorem cell_full (hX : Admissible n D X) :
    cellMoment X = mult (squareCells n) (fun p => point X p ^ point X p) := by
  obtain ⟨zs,perm,off⟩ := pad_square hX
  have eq : mult (squareCells n) (fun p => point X p ^ point X p) =
      mult (X.map Prod.fst ++ zs) (fun p => point X p ^ point X p) := prod_perm (perm.map _)
  have z : mult zs (fun p => point X p ^ point X p) = 1 := by
    rw [mult_congr (g:=fun _ => 1) (fun p hp => by rw [off p hp,Nat.pow_zero]),
      mult_const,Nat.one_pow]
  rw [eq,mult_append,z,Nat.mul_one,mult_map,cellMoment,moment_map]
  exact mult_congr fun _ h => by rw [point_of_mem hX h]

#print axioms cell_full
end QueensGrid

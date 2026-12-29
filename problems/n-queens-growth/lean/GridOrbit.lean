import GridDefs

/-!
# Eight reflected cells and their projections

The row, column and diagonal projections are permutations of two copies
of each of four signed coordinates. Each octet can be recovered from any
of its positions by sorting the two absolute coordinates.
-/
namespace QueensGrid
open QueensGeometry

def oct (u v : Int) : List Cell :=
  [(u,v),(u,-v),(-u,v),(-u,-v),(v,u),(v,-u),(-v,u),(-v,-u)]

def doubled (x y : Int) : List Int := [x,x,-x,-x,y,y,-y,-y]

private def code (x y : Int) : Nat → Int
  | 0 => x
  | 1 => -x
  | 2 => y
  | _ => -y

theorem oct_rows (u v : Int) : ((oct u v).map Prod.fst).Perm (doubled u v) := .refl _

theorem oct_cols (u v : Int) : ((oct u v).map Prod.snd).Perm (doubled u v) :=
  (show [2,3,2,3,0,1,0,1].Perm [0,0,1,1,2,2,3,3] by decide).map (code u v)

theorem oct_sums (u v : Int) : ((oct u v).map plusLine).Perm (doubled (v-u) (u+v)) := by
  refine List.Perm.trans (List.Perm.of_eq ?_)
    ((show [2,1,0,3,2,0,1,3].Perm [0,0,1,1,2,2,3,3] by decide).map (code (v-u) (u+v)))
  simp [oct,plusLine,code]
  omega

theorem oct_diffs (u v : Int) : ((oct u v).map diag).Perm (doubled (v-u) (u+v)) := by
  refine List.Perm.trans (List.Perm.of_eq ?_)
    ((show [1,2,3,0,0,2,3,1].Perm [0,0,1,1,2,2,3,3] by decide).map (code (v-u) (u+v)))
  simp [oct,diag,code]
  omega

variable {u v : Int} {p : Cell}

theorem oct_nodup (hu : 0 < u) (hv : u < v) : (oct u v).Nodup := by
  simp [oct,show u ≠ v by omega, show u ≠ -u by omega,show v ≠ -v by omega,
    show u ≠ -v by omega,show -u ≠ v by omega]

theorem oct_signature (hu : 0 < u) (hv : u < v) (h : p ∈ oct u v) :
    min (p.1.natAbs : Int) p.2.natAbs = u ∧ max (p.1.natAbs : Int) p.2.natAbs = v := by
  simp only [oct,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;> omega

theorem oct_inside {P : Int → Prop} (hu : P u) (hu' : P (-u)) (hv : P v) (hv' : P (-v))
    (h : p ∈ oct u v) : P p.1 ∧ P p.2 := by
  simp only [oct,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hu,hu',hv,hv']

end QueensGrid

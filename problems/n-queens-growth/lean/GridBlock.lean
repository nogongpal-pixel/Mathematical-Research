import GridMass

/-!
# Subdivision of an admissible grid

A coarse coordinate i is replaced by m*i+x, with x in the centered
axis of length m. We work directly with the sparse matrix. In
particular, zero-weight cells need not be inserted before subdivision.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding

variable {q D m : Nat} {X : Matrix} {i j x y : Int}

def blowup (m : Nat) (X : Matrix) : Matrix :=
  X.flatMap fun w => (coordinates m).flatMap fun x => (coordinates m).map fun y =>
    (((m:Int)*w.1.1+x,(m:Int)*w.1.2+y),w.2)

theorem axis_block (hi : AxisN q i) (hx : AxisN m x) :
    AxisN (m*q) ((m:Int)*i+x) := by
  obtain ⟨h,lo,up,rfl⟩ := hi
  obtain ⟨a,al,au,rfl⟩ := hx
  have c := Int.mul_le_mul_of_nonneg_left lo (show (0:Int) ≤ m by omega)
  have d := Int.mul_le_mul_of_nonneg_left up (show (0:Int) ≤ m by omega)
  rw [Int.mul_one] at c
  refine ⟨(m:Int)*h-m+a, by omega, ?_, ?_⟩
  · rw [Int.ofNat_mul]; omega
  rw [Int.ofNat_mul,Int.mul_sub,Int.mul_add,Int.mul_one,Int.mul_left_comm (m:Int) 2]
  omega

theorem block_repr (hm : 0 < m) (hx : AxisN (m*q) x) :
    ∃ i u : Int, AxisN q i ∧ AxisN m u ∧ x=(m:Int)*i+u := by
  obtain ⟨z,lo,up,rfl⟩ := hx
  rw [Int.ofNat_mul] at up ⊢
  have pos : (0:Int) < m := by omega
  have non := Int.ediv_nonneg (show 0 ≤ z-1 by omega) (show (0:Int) ≤ m by omega)
  have lt : (z-1)/(m:Int) < q := (Int.ediv_lt_iff_lt_mul pos).mpr
    (by rw [Int.mul_comm]; omega)
  have lo' := Int.emod_nonneg (z-1) (Int.ne_of_gt pos)
  have up' := Int.emod_lt_of_pos (z-1) pos
  have eq := Int.emod_add_ediv (z-1) (m:Int)
  let h := (z-1)/(m:Int)+1
  let a := (z-1)%(m:Int)+1
  refine ⟨2*h-((q:Int)+1),2*a-((m:Int)+1),⟨h,by unfold h; omega⟩,
    ⟨a,by unfold a; omega⟩,?_⟩
  unfold h a
  rw [Int.mul_sub,Int.mul_left_comm (m:Int) 2,Int.mul_add (m:Int) _ 1,Int.mul_add (m:Int) _ 1,
    Int.mul_one]
  omega

theorem block_unique (hi : AxisN q i) (hj : AxisN q j)
    (hx : AxisN m x) (hy : AxisN m y) (eq : (m:Int)*i+x=(m:Int)*j+y) :
    i=j ∧ x=y := by
  have branch : i=j ∨ i+2≤j ∨ j+2≤i := by
    obtain ⟨a,_,_,rfl⟩ := hi
    obtain ⟨b,_,_,rfl⟩ := hj
    omega
  obtain ⟨a,l,u,rfl⟩ := hx
  obtain ⟨b,l',u',rfl⟩ := hy
  rcases branch with e|l|l
  · subst j; omega
  · have a := Int.mul_le_mul_of_nonneg_left l (show (0:Int) ≤ m by omega)
    rw [Int.mul_add,Int.mul_comm (m:Int) 2] at a
    omega
  have a := Int.mul_le_mul_of_nonneg_left l (show (0:Int) ≤ m by omega)
  rw [Int.mul_add,Int.mul_comm (m:Int) 2] at a
  omega

theorem blowup_inside (ok : Admissible q D X) (m : Nat) :
    ∀ p ∈ blowup m X, AxisN (m*q) p.1.1 ∧ AxisN (m*q) p.1.2 := by
  intro p hp
  obtain ⟨w,hw,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hp
  exact ⟨axis_block (ok.inside w hw).1 (coord_mem.mp hx),
    axis_block (ok.inside w hw).2 (coord_mem.mp hy)⟩

theorem blowup_nd (ok : Admissible q D X) (m : Nat) :
    ((blowup m X).map Prod.fst).Nodup := by
  simp only [blowup,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.pairwise_flatMap.mpr
  constructor
  · intro w _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      apply List.pairwise_map.mpr
      exact (coord_nd m).imp (fun {_ _} ne h => ne (Int.add_left_cancel (Prod.mk.inj h).2))
    apply (coord_nd m).imp
    intro u v ne a ha b hb eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact ne (Int.add_left_cancel (Prod.mk.inj eq).1)
  apply (List.pairwise_map.mp ok.nodup).imp_of_mem
  intro w z hw hz ne a ha b hb eq
  obtain ⟨x,hx,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
  obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  obtain ⟨dx,dy⟩ := Prod.mk.inj eq
  obtain ⟨i,j⟩ := ok.inside w hw
  obtain ⟨s,t⟩ := ok.inside z hz
  exact ne (Prod.ext (block_unique i s (coord_mem.mp hx) (coord_mem.mp hu) dx).1
    (block_unique j t (coord_mem.mp hy) (coord_mem.mp hv) dy).1)

theorem blowup_total (m : Nat) (X : Matrix) (g : Cell × Nat → Nat) :
    total (blowup m X) g =
      total X (fun w => total (coordinates m) (fun x => total (coordinates m)
        (fun y => g (((m:Int)*w.1.1+x,(m:Int)*w.1.2+y),w.2)))) := by
  simp only [blowup,total_flatMap,total_map]

theorem coordinate_single (hx : AxisN m x) (b : Nat) :
    total (coordinates m) (fun u => if u=x then b else 0) = b := by
  calc
    _ = total (coordinates m) (fun u => indicator u x * b) := by
      apply total_congr
      intro u _
      by_cases h : u=x <;> simp [indicator,h]
    _ = _ := by rw [total_mul,unique_hit (coord_nd m) (coord_mem.mpr hx),Nat.one_mul]

theorem block_single (hi : AxisN q i) (hj : AxisN q j) (hx : AxisN m x) (b : Nat) :
    total (coordinates m) (fun u => total (coordinates m)
      (fun _ => if (m:Int)*j+u=(m:Int)*i+x then b else 0)) =
        (if j=i then b else 0) * m := by
  have len : (coordinates m).length = m := by simp [coordinates]
  simp only [total_const,len]
  by_cases he : j=i
  · subst j
    simp only [Int.add_right_inj,if_true]
    calc
      _ = total (coordinates m) (fun u => if u=x then b*m else 0) := by
        apply total_congr
        intro u _
        split <;> simp [Nat.mul_comm]
      _ = _ := coordinate_single hx _
  rw [if_neg he,Nat.zero_mul]
  calc
    _ = total (coordinates m) (fun _ => 0) := by
      apply total_congr
      intro u hu
      rw [if_neg (fun e => he (block_unique hj hi (coord_mem.mp hu) hx e).1),Nat.mul_zero]
    _ = 0 := by simp [total_const]

theorem blowup_rows (ok : Admissible q D X) (hi : AxisN q i) (hx : AxisN m x) :
    load (blowup m X) Prod.fst ((m:Int)*i+x) = m*D := by
  rw [load,blowup_total,Nat.mul_comm,←ok.rows i hi, load,←total_mul]
  apply total_congr
  intro w hw
  exact block_single hi (ok.inside w hw).1 hx w.2

theorem blowup_columns (ok : Admissible q D X) (hi : AxisN q i) (hx : AxisN m x) :
    load (blowup m X) Prod.snd ((m:Int)*i+x) = m*D := by
  rw [load,blowup_total,Nat.mul_comm,←ok.columns i hi, load,←total_mul]
  apply total_congr
  intro w hw
  rw [interchange]
  exact block_single hi (ok.inside w hw).2 hx w.2

end QueensGrid

import GridBlock

/-!
# Diagonal interpolation on the refined grid

For a fine line numbered m*j+a, the first a local rows meet coarse
line j+1. The other m-a rows meet line j. The sign of the second
coordinate changes the unique local column but leaves its existence
unchanged.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensPadding QueensUpper

variable {q D m a i : Nat} {X : Matrix} {f : Cell → Int} {p : Cell} {u : Int}

private theorem axis_reverse (x : Int) : AxisN m (-x) ↔ AxisN m x := by
  constructor <;> rintro ⟨a,h,l,e⟩ <;> exact ⟨(m:Int)+1-a,by omega⟩

private theorem slot (hl : 0 ≤ u) (hu : u < (m:Int)) (t : Int) :
    (0 ≤ u+(m:Int)*t ∧ u+(m:Int)*t < (m:Int)) ↔ t=0 := by
  constructor
  · intro h
    by_cases hneg : t < 0
    · have n := Int.mul_le_mul_of_nonneg_left (show t ≤ -1 by omega) (show (0:Int) ≤ m by omega)
      rw [Int.mul_neg_one] at n
      omega
    by_cases hpos : 0 < t
    · have n := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t by omega) (show (0:Int) ≤ m by omega)
      rw [Int.mul_one] at n
      omega
    omega
  rintro rfl
  simp only [Int.mul_zero,Int.add_zero]
  exact ⟨hl,hu⟩

private theorem local_column (ha : a<m) (hi : i<m) (h j : Int) :
    AxisN m (2*((i:Int)+1)-((m:Int)+1) - 2*((m:Int)*(j-h)+a)) ↔
      h = if i<a then j+1 else j := by
  let r := (i:Int)-a+(m:Int)*(h-j)
  have shape : AxisN m (2*((i:Int)+1)-((m:Int)+1) - 2*((m:Int)*(j-h)+a)) ↔
      0 ≤ r ∧ r < (m:Int) := by
    unfold r
    rw [Int.mul_sub,Int.mul_sub]
    constructor
    · rintro ⟨b,hb,bu,e⟩
      omega
    intro hr
    exact ⟨(i:Int)-a+((m:Int)*h-(m:Int)*j)+1,by omega⟩
  rw [shape]
  by_cases l : i<a
  · have b : 0 ≤ (i:Int)-a+m := by omega
    have t : (i:Int)-a+m < (m:Int) := by omega
    have e : r = (i:Int)-a+m+(m:Int)*(h-j-1) := by
      unfold r
      rw [Int.mul_sub (m:Int) (h-j),Int.mul_one]
      omega
    rw [e,slot b t,if_pos l]
    omega
  rw [if_neg l]
  exact (slot (m:=m) (u:=(i:Int)-a) (by omega) (by omega) (h-j)).trans (by omega)

theorem coarse_even (hf : f=plusLine ∨ f=diag) (hp : AxisN q p.1 ∧ AxisN q p.2) :
    ∃ h : Int, f p = 2*h := by
  obtain ⟨⟨i,_,_,di⟩,⟨j,_,_,dj⟩⟩ := hp
  rcases hf with rfl|rfl
  · exact ⟨i+j-((q:Int)+1),by unfold plusLine; omega⟩
  exact ⟨i-j,by unfold diag; omega⟩

private theorem split_column (hf : f=plusLine ∨ f=diag) (hp : AxisN q p.1 ∧ AxisN q p.2)
    (j : Int) (ha : a < m) (hi : i < m) :
    ∃ y : Int, (AxisN m y ↔ f p=2*(if i<a then j+1 else j)) ∧
      ∀ z, (f ((m:Int)*p.1+(2*((i:Int)+1)-((m:Int)+1)),(m:Int)*p.2+z) =
        2*((m:Int)*j+a)) ↔ z=y := by
  obtain ⟨h,e⟩ := coarse_even hf hp
  let y := 2*((i:Int)+1)-((m:Int)+1) - 2*((m:Int)*(j-h)+a)
  have valid : AxisN m y ↔ f p=2*(if i<a then j+1 else j) := by
    rw [e]
    exact (local_column ha hi h j).trans (by omega)
  have v := congrArg (fun t => (m:Int)*t) e
  change (m:Int)*f p=(m:Int)*(2*h) at v
  rw [Int.mul_left_comm (m:Int) 2] at v
  rcases hf with rfl|rfl
  · refine ⟨-y,(axis_reverse y).trans valid,?_⟩
    intro z
    unfold plusLine at v ⊢
    rw [Int.mul_add] at v
    unfold y
    rw [Int.mul_sub]
    omega
  refine ⟨y,valid,?_⟩
  intro z
  unfold diag at v ⊢
  rw [Int.mul_sub] at v
  unfold y
  rw [Int.mul_sub]
  omega

private theorem column_total (hf : f=plusLine ∨ f=diag) (hp : AxisN q p.1 ∧ AxisN q p.2)
    (j : Int) (ha : a<m) (hi : i<m) (b : Nat) :
    total (coordinates m) (fun z => if
      f ((m:Int)*p.1+(2*((i:Int)+1)-((m:Int)+1)),(m:Int)*p.2+z) = 2*((m:Int)*j+a)
        then b else 0) = (if f p=2*(if i<a then j+1 else j) then b else 0) := by
  obtain ⟨y,valid,eq⟩ := split_column hf hp j ha hi
  simp only [eq]
  by_cases h : f p=2*(if i<a then j+1 else j)
  · rw [if_pos h]
    exact coordinate_single (valid.mpr h) b
  rw [if_neg h]
  calc
    _ = total (coordinates m) (fun _ => 0) := by
      apply total_congr
      intro z hz
      exact if_neg (fun (e : z=y) => h (valid.mp (e ▸ coord_mem.mp hz)))
    _ = 0 := by simp [total_const]

private theorem breakpoint (ha : a<m) (s t : Nat) :
    total (List.range m) (fun i => if i<a then s else t) = t*(m-a) + s*a := by
  have split : List.range m =
      List.range a ++ (List.range (m-a)).map (fun i => a+i) := by
    rw [← List.range_add,Nat.add_sub_of_le (Nat.le_of_lt ha)]
  rw [split,total_append,total_map]
  have l : total (List.range a) (fun i => if i<a then s else t) =
      total (List.range a) (fun _ => s) := total_congr fun i hi => if_pos (List.mem_range.mp hi)
  have r : total (List.range (m-a)) (fun i => if a+i<a then s else t) =
      total (List.range (m-a)) (fun _ => t) := total_congr fun _ _ => if_neg (by omega)
  rw [l,r,total_const,total_const,List.length_range,List.length_range]
  ac_rfl

private theorem split_total (hf : f=plusLine ∨ f=diag) (hp : AxisN q p.1 ∧ AxisN q p.2)
    (j : Int) (ha : a<m) (b : Nat) :
    total (coordinates m) (fun x => total (coordinates m) (fun y =>
      if f ((m:Int)*p.1+x,(m:Int)*p.2+y) = 2*((m:Int)*j+a) then b else 0)) =
      (if f p=2*j then b else 0)*(m-a) + (if f p=2*(j+1) then b else 0)*a := by
  rw [← breakpoint ha]
  unfold coordinates
  rw [total_map]
  apply total_congr
  intro i hi
  have col := column_total hf hp j ha (List.mem_range.mp hi) b
  by_cases l : i<a <;> simpa only [l,if_true,if_false] using col

theorem blowup_load (ok : Admissible q D X) (hf : f=plusLine ∨ f=diag)
    (j : Int) (ha : a<m) :
    load (blowup m X) f (2*((m:Int)*j+a)) =
      (m-a)*load X f (2*j) + a*load X f (2*(j+1)) := by
  rw [Nat.mul_comm (m-a),Nat.mul_comm a]
  unfold load
  rw [blowup_total,←total_mul,←total_mul,←total_add]
  exact total_congr fun w hw => split_total hf (ok.inside w hw) j ha w.2

#print axioms blowup_load
end QueensGrid

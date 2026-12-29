import Balanced
import WidthPower
import WeightLabels

/-!
# Initial tracking and normalizer checks

At the empty history both residuals equal kD, so every score is
the original weight multiplied by the same integer. Primary balance
and the deviation of the total mass then suffice for the tracking
guard. The normalizer lower test is checked independently of the
choice of any additional monitor.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensChain QueensWalk
open QueensGrowth (width Eventually width_eventually)

variable {k H : Nat} {c : Int} {f : Density k}

private theorem large_scale {W : Nat} (hw : 1 ≤ W) (big : 8*H*W^14 ≤ k) :
    2*H ≤ k ∧ W*H ≤ k ∧ W^4*H ≤ k ∧ 4*H*(2*(k*W^14)) ≤ k*k := by
  have low : H*W^14 ≤ k := by rw [Nat.mul_assoc 8] at big; omega
  have a : 2*H ≤ k := by
    have h := Nat.le_mul_of_pos_right (8*H) (Nat.pow_pos hw (n:=14))
    omega
  have b : W*H ≤ k := by
    rw [Nat.mul_comm]
    have h : W^1 ≤ W^14 := Nat.pow_le_pow_right hw (by decide)
    rw [Nat.pow_one] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) low
  have d : W^4*H ≤ k := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw (by decide))) low
  refine ⟨a,b,d,?_⟩
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right k big)
  rw [show 8=4*2 by rfl]
  ac_rfl

private theorem total_scale {D S W A : Nat}
    (sum : ((S:Int) - ((k*D : Nat):Int)).natAbs ≤ H*D)
    (size : 2*H ≤ k ∧ W*H ≤ k ∧ W^4*H ≤ k ∧ 4*H*A ≤ k*k) :
    W^4*S ≤ (W^4+1)*(k*D) ∧ (W-1)*(k*D) ≤ W*S ∧ 2*(H*D)*A ≤ S*k := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := size
  have u : S ≤ k*D + H*D := by omega
  have v : k*D ≤ S+H*D := by omega
  refine ⟨?_,?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul]
    have h := Nat.mul_le_mul_left (W^4) u
    rw [Nat.mul_add,← Nat.mul_assoc _ H D] at h
    exact Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_right D h₃) _)
  · have h := Nat.mul_le_mul_left W v
    rw [Nat.mul_add,← Nat.mul_assoc _ H D] at h
    rw [Nat.sub_mul,Nat.one_mul]
    have b := Nat.mul_le_mul_right D h₂
    omega
  · have s : k*D ≤ 2*S := by
      have p := Nat.mul_le_mul_right D h₁
      rw [Nat.mul_assoc] at p
      omega
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = (4*H*A)*D := by rw [show 4=2*2 by rfl]; ac_rfl
      _ ≤ k*k*D := Nat.mul_le_mul_right _ h₄
      _ = k*(k*D) := Nat.mul_assoc _ _ _
      _ ≤ k*(2*S) := Nat.mul_le_mul_left _ s
      _ = _ := by ac_rfl

private theorem initial_primary {D S A x : Nat}
    (sum : ((S:Int) - ((k*D : Nat):Int)).natAbs ≤ H*D)
    (budget : 2*(H*D)*A ≤ S*k) (balance : k*((x:Int) - D).natAbs ≤ H*D) :
    HitBound A 1 S x k 1 := by
  have u : x ≤ D + ((x:Int) - D).natAbs := by omega
  have v := Nat.mul_le_mul_left k u
  rw [Nat.mul_add, Nat.mul_comm k x] at v
  have h : x*k ≤ S + 2*(H*D) := by omega
  rw [HitBound,Nat.one_mul,Nat.mul_one,Nat.mul_add]
  have p := Nat.mul_le_mul_right A h
  rw [Nat.add_mul] at p
  exact Nat.le_trans p (Nat.add_le_add_left budget _)

private theorem initial_label {D S A y : Nat}
    (sum : ((S:Int) - ((k*D : Nat):Int)).natAbs ≤ H*D)
    (budget : 2*(H*D)*A ≤ S*k) (slack : y ≤ D) :
    HitBound A 1 S y (k*D) y := by
  have h : k*D ≤ S + H*D := by omega
  have b : H*D*A ≤ S*k := by rw [Nat.mul_assoc 2] at budget; omega
  rw [HitBound,Nat.mul_one,Nat.mul_add]
  calc
    _ ≤ y*(S+H*D)*A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = S*(y*A) + (H*D*A)*y := by rw [Nat.mul_add, Nat.add_mul]; ac_rfl
    _ ≤ S*(y*A) + S*k*D := Nat.add_le_add_left (Nat.mul_le_mul b slack) _
    _ = _ := by rw [Nat.mul_assoc S k D]

private theorem scaled_hit {A S x X Y : Nat} (w : Nat) (h : HitBound A 1 S x X Y) :
    HitBound A 1 (S*w) (x*w) X Y := by
  unfold HitBound at *
  refine Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.le_trans (Nat.mul_le_mul_right w h) (Nat.le_of_eq ?_)) <;> ac_rfl

theorem initial_moves (k : Nat) (c : Int) :
    boardMoves k c (fun _ => false) [] = edges k := by
  unfold boardMoves
  rw [if_neg (by decide)]
  exact List.filter_eq_self.mpr (fun _ _ => rfl)

private theorem initial_scale (f : Density k) (c : Int) (hk : 0 < k) :
    ∃ w, score f c 0 = (fun e => f.w e * w) ∧ common f c 0 = (k*f.D)^2*w := by
  let w := common f c 0 / (k*f.D)^2
  have eq : ∀ e, den f c 0 e = (k*f.D)^2 := by
    intro e
    simp [den,residual,Nat.max_eq_right (show 1 ≤ k*f.D from Nat.mul_pos hk f.pos),Nat.pow_two]
  refine ⟨w,?_,?_⟩
  · funext e
    rw [score,eq]
  have he : ((1,2):Cell) ∈ edges k := mem_edges.mpr (by simp [Valid]; omega)
  have dvd : den f c 0 (1,2) ∣ common f c 0 :=
    QueensGrowth.divides_prod (List.mem_map.mpr ⟨_,he,rfl⟩)
  rw [eq] at dvd
  exact (Nat.mul_div_cancel' dvd).symm

private theorem primary_scale (f : Density k) (w : Nat) (j : Int) :
    primaryScore (edges k) (fun e => f.w e * w) j = primaryScore (edges k) f.w j * w := by
  unfold primaryScore
  rw [← total_mul]
  exact total_eq (fun e _ => by split <;> simp)

private theorem label_scale (f : Density k) (w : Nat) (c d : Int) :
    labelScore c (edges k) (fun e => f.w e * w) d = load f c d * w := by
  unfold labelScore load
  rw [← total_mul]
  exact total_eq (fun e _ => by split <;> simp)

theorem initial_check (b : Balanced f c H)
    (sum : ((sumW f : Int) - ((k*f.D : Nat) : Int)).natAbs ≤ H*f.D)
    (big : 8*H*(width k)^14 ≤ k) (hk : 0 < k) :
    tracking f c [] = false ∧ floorTerm f 0 * common f c 0 ≤ unit f * Z f c [] := by
  obtain ⟨w,q,u⟩ := initial_scale f c hk
  obtain ⟨top,bot,budget⟩ := total_scale sum (large_scale (by unfold width; omega) big)
  have norm : Z f c [] = sumW f * w := by
    rw [Z,initial_moves,List.length_nil,q,total_mul]
    rfl
  constructor
  · apply tracking_clear.mpr
    rw [initial_moves,List.length_nil]
    constructor
    · rw [norm,ceiling,Nat.sub_zero,u,coefficient]
      refine Nat.le_trans (Nat.le_of_eq ?_)
        (Nat.le_trans (Nat.mul_le_mul_right (k^2*(k*f.D)^2*w) top)
          (Nat.le_of_eq ?_)) <;> ac_rfl
    · intro e he
      obtain ⟨lo,hi⟩ := mem_grid.mp (List.mem_filter.mp he).1
      have prim (j : Int) (hj : j ∈ indices k) :=
        scaled_hit w (initial_primary sum budget (b.primary j hj))
      have diag (d : Int) :=
        scaled_hit w (initial_label sum budget (Nat.le_of_lt (b.strict d)))
      have res (d : Int) : residual f c 0 d = k*f.D := by
        simp [residual,Nat.max_eq_right (show 1 ≤ k*f.D from Nat.mul_pos hk f.pos)]
      unfold vertexCheck
      dsimp only
      rw [q,total_mul,primary_scale,primary_scale,label_scale,label_scale,
        Nat.sub_zero,res,res]
      exact ⟨prim _ lo,prim _ hi,diag _,diag _⟩
  · rw [floorTerm,Nat.sub_zero,u,unit,coefficient,norm]
    refine Nat.le_trans (Nat.le_of_eq ?_)
      (Nat.le_trans (Nat.mul_le_mul_right (k^2*(k*f.D)^2*w) bot)
        (Nat.le_of_eq ?_)) <;> ac_rfl

theorem eventual_initial (H : Nat) :
    Eventually (fun k => ∀ (f : Density k) (c : Int), Balanced f c H →
      ((sumW f : Int) - ((k*f.D : Nat) : Int)).natAbs ≤ H*f.D →
      tracking f c [] = false ∧ floorTerm f 0 * common f c 0 ≤ unit f * Z f c []) := by
  obtain ⟨N,hN⟩ := width_eventually 15
  refine ⟨N+2^(8*H),?_⟩
  intro k hk f c b sum
  have pos := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2) (n:=8*H))
    (show 2^(8*H) ≤ k by omega)
  have scale : 8*H ≤ width k :=
    Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt pos)).mpr (by omega)) (Nat.le_add_right _ _)
  apply initial_check b sum _ pos
  have h := hN k (Nat.le_trans (Nat.le_add_right _ _) hk)
  rw [show 15=14+1 by rfl,Nat.pow_succ,Nat.mul_comm] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ scale) h

#print axioms eventual_initial
end QueensGreedy

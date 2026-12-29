import VEstimate

/-! The initial observation is exactly the scaled incidence discrepancy.
In particular the initial label signals vanish. -/
namespace QueensV
open QueensGeometry QueensGreedy QueensOrient QueensSwitch QueensChain QueensWalk
open QueensGrowth (width)

variable {k H M B : Nat} {c : Int} {f : Density k} {v : V}

theorem initial_X (cl : Clear f c M) (hk : 0 < k) (v : V) :
    X f c M [] v = M/f.D * hits c (edges k) f.w v := by
  have mov : moves k c [] = edges k := initial_moves k c
  rw [X,mov,hits,← total_left]
  apply total_eq
  intro e he
  by_cases inc : v ∈ verts c e
  · simp only [if_pos inc,r,t,List.length_nil,Nat.zero_mul,Nat.sub_zero,← Nat.mul_assoc]
    exact start_coefficient cl hk e he
  simp [inc]

theorem initial_frozen (cl : Clear f c M) (hk : 0 < k) (v : V) :
    (frozen f c M v []).natAbs =
      M/f.D * ((hits c (edges k) f.w v : Int) - level f c v).natAbs := by
  rw [frozen_live f M (show live c [] v by simp [live]),initial_X cl hk v,
    Int.ofNat_mul,Int.ofNat_mul,← Int.mul_sub,Int.natAbs_mul,Int.natAbs_ofNat]

private theorem initial_budget (k H : Nat) : H ≤ 64*fieldSize H*width k^4 := by
  have : H ≤ fieldSize H := Nat.le_mul_of_pos_right H (Nat.pow_pos (Nat.succ_pos H))
  have hw : 0 < width k := by unfold width; omega
  exact Nat.le_trans this (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (show 0 < 64 by decide)) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hw)))

theorem start_signals (bal : Balanced f c H) (cl : Clear f c M) (hk : 0 < k)
    (scale : k*B = 64*fieldSize H*width k^4*M) :
    ∀ g ∈ signals f c M, (g []).natAbs ≤ B := by
  intro g hg
  obtain ⟨⟨b,j⟩,hv,rfl⟩ := List.mem_map.mp hg
  rw [initial_frozen cl hk]
  cases b with
  | false =>
    have eq : hits c (edges k) f.w (false,j) = primaryScore (edges k) f.w j := by
      simp [hits,primaryScore,primary_iff]
    rw [eq,show level f c (false,j) = f.D from rfl]
    apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_left_comm,scale]
    calc
      _ ≤ M/f.D * (H*f.D) :=
        Nat.mul_le_mul_left _ (bal.primary j (primary_population.mp hv))
      _ = H*M := by rw [Nat.mul_left_comm,Nat.div_mul_cancel cl.div]
      _ ≤ _ := Nat.mul_le_mul_right M (initial_budget k H)
  | true =>
    have eq : hits c (edges k) f.w (true,j) = load f c j := by
      apply total_eq
      intro e he
      simp only [label_iff he]
    simp [eq,level]

#print axioms start_signals
end QueensV

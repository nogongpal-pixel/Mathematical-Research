import FoldCells
import FoldScale

/-! One regularity constant works for every sufficiently large crop
of a fixed positive seed, for either parity. -/
namespace QueensFold
open QueensGrid QueensGeometry QueensOrient QueensChain
open QueensGreedy (Density Balanced sumW primaryScore)
open QueensGrowth (Eventually)

theorem balanced_family {q C : Nat} (hq : 0<q) (hC : 0<C) :
    ∃ H, 0<H ∧ Eventually (fun k => ∀ (m : Nat) (X : Matrix) (c : Int),
      Crop k (m*q) (m*C) C X c → m*q ≤ 4*k+4*q →
      (∀ j ∈ indices k, let L := primaryScore (edges k) (W X c) j
        L ≤ 4*(m*C) ∧ 4*(m*C) ≤ L + C*(4*(m*q)-8*(2*k-1))) →
      (∀ d ∈ indices (2*k), use k X c d ≤ 4*(m*(C-1))) →
      ∃ f : Density k, f.D = S k X c ∧ f.w = (fun e => k * W X c e) ∧
        sumW f=k*f.D ∧ Balanced f c H) := by
  refine ⟨regularity q C,Nat.succ_pos _,q*(cropError q C+1)+regularity q C+1,?_⟩
  intro k large m X c crop outer primary diags
  have hk : 0<k := by omega
  have e : C*(4*(m*q)-8*(2*k-1)) ≤ cropError q C :=
    Nat.mul_le_mul_left C (show 4*(m*q)-8*(2*k-1) ≤ 16*q+8 by omega)
  obtain ⟨hi,lo⟩ := S_bounds crop hk primary
  have bounds := norm_bounds hq hC large crop.size outer e hi lo
  exact folded_density crop.hc hk bounds (fun _ he => edge_bounds crop he) primary diags

theorem parameter_bounds {q C : Nat} (hq : 0<q) (hC : 0<C) :
    ∃ B, 0<B ∧ Eventually (fun k => ∀ m s, 4*k+2 ≤ m*q → m*q ≤ 4*k+4*q →
      s ≤ k*(4*(m*C)) → k*(4*(m*C)) ≤ s+k*(C*(4*(m*q)-8*(2*k-1))) →
      m*C ≤ B*k ∧ (m*q)*(m*C)-s ≤ B*k ∧ k*k ≤ q*s) := by
  let E := cropError q C
  let B := 8*C + (4*q)*(8*C) + E + 1
  refine ⟨B,Nat.succ_pos _,q*(E+1)+1,?_⟩
  intro k large m s inside outer _ lo
  have qk : q ≤ k := Nat.le_trans
    (Nat.le_mul_of_pos_right q (show 0<E+1 by omega)) (by omega)
  have em : E+1 ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [Nat.mul_comm]
    omega
  have err : C*(4*(m*q)-8*(2*k-1)) ≤ E :=
    Nat.mul_le_mul_left C (show 4*(m*q)-8*(2*k-1) ≤ 16*q+8 by omega)
  have low := Nat.le_trans lo (Nat.add_le_add_left (Nat.mul_le_mul_left k err) s)
  have top : m ≤ 8*k := Nat.le_trans (Nat.le_mul_of_pos_right _ hq) (by omega)
  have first : m*C ≤ (8*C)*k := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ top
  refine ⟨Nat.le_trans first (Nat.mul_le_mul_right k (show 8*C ≤ B by unfold B; omega)),?_,?_⟩
  · have small : E + 4*q*(8*C) ≤ B := by unfold B; omega
    have a := Nat.mul_le_mul_right (m*C) outer
    have d := Nat.mul_le_mul_left (4*q) first
    calc
      _ ≤ (4*k+4*q)*(m*C)-s := Nat.sub_le_sub_right a _
      _ ≤ k*E+(4*q)*((8*C)*k) := by
        rw [Nat.add_mul,show 4*k*(m*C)=k*(4*(m*C)) by ac_rfl]
        omega
      _ = (E+4*q*(8*C))*k := by rw [Nat.add_mul,Nat.mul_comm k E,Nat.mul_assoc (4*q)]
      _ ≤ _ := Nat.mul_le_mul_right _ small
  have mC : m ≤ m*C := Nat.le_mul_of_pos_right _ hC
  have sum := Nat.mul_le_mul_left k (show m+E ≤ 4*(m*C) by omega)
  rw [Nat.mul_add] at sum
  have min : k*m ≤ s := by omega
  calc
    _ ≤ k*(m*q) := Nat.mul_le_mul_left _ (by omega)
    _ = q*(k*m) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left q min

#print axioms parameter_bounds
#print axioms balanced_family
end QueensFold

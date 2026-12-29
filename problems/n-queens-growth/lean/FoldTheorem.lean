import FoldPrice
import FoldBalance
import FoldSeed
import FoldTransfer
import FoldStatic
import FoldRaw
import GridStrictRich
import GridSource
import GridLimit

/-!
# Unconditional initial weights
A single strict witness supplies every sufficiently large target order,
including both parity choices. The grid and its regularity constant are
chosen before the size of the matching board.
-/
namespace QueensFold
open QueensGrid QueensGreedy QueensGrowth

theorem approximation {c : Int} (hc : c=0 ∨ c=1) : Approximation c := by
  intro u v low t ht
  obtain ⟨hu,hv,x,y,hx,hy,gap,bad⟩ := low
  obtain ⟨n,D,b,X,hn,hd,hb,ok,rich⟩ := noncover_witness bad
  obtain ⟨q,C,Y,hq,hC,valid,high,full,strict⟩ := strict_rich hn hd hb hy ok rich
  obtain ⟨H,hH,M₁,family⟩ := balanced_family hq hC
  obtain ⟨B,hB,M₂,params⟩ := parameter_bounds hq hC
  obtain ⟨M₃,price⟩ := price_gap hu hv hy gap hq hB b
  refine ⟨H,hH,M₁+M₂+M₃+2^(192*t)+1,?_⟩
  intro k large
  have power : 0 < 2^(192*t) := Nat.pow_pos (by decide)
  have hk : 0<k := by omega
  obtain ⟨m,hm,outer,crop,big,diags⟩ := seed_crop hq valid high full strict k hc
  have rows := fun j hj => primary_bounds crop (j:=j) hj
  obtain ⟨f,fd,fw,sum,bal⟩ := family k (by omega) m _ c crop outer rows diags
  refine ⟨f,bal,?_⟩
  obtain ⟨cap,near⟩ := S_bounds crop hk rows
  obtain ⟨den,lost,floor⟩ := params k (by omega) m _ crop.size outer cap near
  have p := price k (by omega) c _ _ _ hc crop.size cap den lost floor
  have raw := raw_bound crop (Nat.mul_pos hm hC) cap
  have top : k*(4*(m*C)) ≤ (m*q)*(m*C) := by
    rw [← Nat.mul_assoc,Nat.mul_comm k 4]
    have := crop.size
    exact Nat.mul_le_mul_right _ (by omega)
  have est := rich_transfer hx (Nat.mul_pos hm hq) (Nat.le_trans cap top) big raw p
  have stat := fold_static hc bal.strict hk fd fw sum cap est
  exact energy_static hc bal.strict hb ht (by omega) sum stat

#print axioms approximation
end QueensFold

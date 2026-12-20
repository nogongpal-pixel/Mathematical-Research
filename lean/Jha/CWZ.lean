import Jha.CCert

/-! Take the linear coefficient of the WZ identity on the finite grid. -/
namespace Jha.C
open TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1200000 in
theorem wz {m n k : ℕ} (hp : 5 < p) (hm : 2*m+1=p) (hn : n < m)
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    g p n (k+1) - g p n k = f p (n+1) k - f p n k := by
  have hb : fst ((pt p k + (n:A p) + 1)^5) ≠ 0 := by
    rw [fst_pow]
    apply pow_ne_zero
    simpa [pt] using scalar_ne (p:=p) (k:=k+n+1) (by omega) (by omega)
  have ha := combine (k := 2*pt p k + (n:A p)) hb (d_nonzero (n:=n) hp (by omega))
    (step_w (p:=p) (n:=n) hk (by omega)) (step_n (p:=p) (n:=n) hk (by omega) (by omega))
    (polynomial (n:A p) (pt p k))
  unfold g f
  rw [pt_succ, ← snd_sub, ← snd_sub]
  apply congrArg snd
  simp only [G, F, Nat.cast_succ, add_sub_cancel_right, add_sub_right_comm (pt p k) 1
    (2*(n:A p)), ← add_assoc (2*pt p k) (n:A p) 1]
  exact ha

end Jha.C

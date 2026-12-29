import Azuma
import Scale

/-! Finite unions of two-sided martingale tails, allowing distinct
jump scales and horizons for each witness. -/
namespace QueensAzuma
open QueensChain QueensGrowth
variable {α β : Type}
variable {ps : List α} {w : α → Nat} {bad : α → Bool} {h k : Nat}

theorem rare_union {events : List β} {hit : β → α → Bool}
    (cover : ∀ p ∈ ps, bad p → ∃ e ∈ events, hit e p)
    (bound : ∀ e ∈ events, massIf ps w (hit e) * 2^h ≤ 2 * total ps w)
    (size : 2*events.length*(width k * width k) ≤ 2^h) :
    ((ps.filter bad).map w).sum * (width k * width k) ≤ (ps.map w).sum := by
  let f := fun (p : α) (e : β) => if hit e p then w p else 0
  have sub : massIf ps w bad ≤ total events (fun e => massIf ps w (hit e)) := by
    change massIf ps w bad ≤ total events (fun e => total ps (fun p => f p e))
    rw [← interchange]
    apply total_le
    intro p hp
    split
    · rename_i yes
      obtain ⟨e,he,u⟩ := cover p hp yes
      have v := term_le he (f p)
      simpa only [f,if_pos u] using v
    exact Nat.zero_le _
  have u : massIf ps w bad * 2^h ≤ events.length * (2*total ps w) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ sub) ?_
    rw [← total_mul,← total_const]
    exact total_le bound
  rw [filter_mass]
  apply Nat.le_of_mul_le_mul_right (c := 2^h) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_right_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ u) ?_
  change _ ≤ total ps w * 2^h
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ size)
  exact Nat.le_of_eq (by ac_rfl)

theorem event_budget {N : Nat} (size : N ≤ (2*k+1)^5) :
    2*N*(width k * width k) ≤ 2^(8*width k) := by
  have hw : 2*k+1 ≤ 2^width k := by
    have p := Nat.lt_log2_self (n := k)
    unfold width
    rw [Nat.pow_succ]
    omega
  have h1 : width k ≤ 2^width k := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : 2 ≤ 2^width k := Nat.le_trans (by unfold width; omega) h1
  have h3 := Nat.le_trans size (Nat.pow_le_pow_left hw 5)
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) (Nat.mul_le_mul h1 h1))
    (Nat.le_of_eq ?_)
  rw [Nat.mul_comm 8, Nat.pow_mul]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  ac_rfl

end QueensAzuma

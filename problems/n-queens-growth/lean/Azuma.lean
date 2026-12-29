import AzumaLaw
import AzumaRatio

/-!
# A finite Azuma bound over the integers

The two-sided tail at displacement T has at most 2/2^h of the mass
whenever n ≤ sh, |increments| ≤ B < L, 2sB² ≤ L², and T ≥ 2hL.
No divisibility condition is imposed on the masses or the threshold.
-/

namespace QueensAzuma
open QueensChain
variable {α : Type}
variable {ps : List α} {w : α → Nat} {X : Nat → α → Int} {n B L i T h s : Nat}

def massIf (ps : List α) (w : α → Nat) (bad : α → Bool) :=
  total ps (fun p => if bad p then w p else 0)

theorem filter_mass (ps : List α) (w : α → Nat) (bad : α → Bool) :
    ((ps.filter bad).map w).sum = massIf ps w bad := by
  unfold massIf
  induction ps with
  | nil => rfl
  | cons p ps ih => cases eq : bad p <;> simp [eq,ih]

def high (X : Nat → α → Int) (i T : Nat) (p : α) := decide ((T:Int) ≤ X i p)
def excursion (X : Nat → α → Int) (i T : Nat) (p : α) := decide (T ≤ (X i p).natAbs)

theorem Centered.markov (law : Centered ps w X n B) (hb : B < L) (hi : i ≤ n) (T : Nat) :
    massIf ps w (high X i T) * (base L^(i*B) * (L+1)^T) ≤
    potential ps w X B L i * L^T := by
  unfold massIf potential
  rw [← total_mul,← total_mul]
  apply total_le
  intro p hp
  split
  · rename_i hit
    have large : (T:Int) ≤ X i p := of_decide_eq_true hit
    rw [Nat.mul_assoc (w p) (tilt _ _ _)]
    exact Nat.mul_le_mul_left _ (tilt_above (by omega) (law.distance hi p hp) large)
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem Centered.tail_ratio (law : Centered ps w X n B) (hb : B < L) (hi : i ≤ n) (T : Nat) :
    massIf ps w (high X i T) * ((L*L-B*B)^i * (L+1)^T) ≤
    total ps w * ((L*L)^i * L^T) := by
  have pos : 0 < base L := Nat.mul_pos (Nat.succ_pos _) (by omega)
  apply Nat.le_of_mul_le_mul_right (c := base L^(i*B)) _ (Nat.pow_pos pos)
  calc
    _ = massIf ps w (high X i T) * (base L^(i*B) * (L+1)^T) * (L*L-B*B)^i := by ac_rfl
    _ ≤ potential ps w X B L i * L^T * (L*L-B*B)^i :=
      Nat.mul_le_mul_right _ (law.markov hb hi T)
    _ = potential ps w X B L i * (L*L-B*B)^i * L^T := by ac_rfl
    _ ≤ total ps w * (L*L)^i * base L^(i*B) * L^T :=
      Nat.mul_le_mul_right _ (law.exponential hb hi)
    _ = _ := by ac_rfl

theorem Centered.upper_tail (law : Centered ps w X n B) (hb : B < L)
    (budget : 2*s*(B*B) ≤ L*L) (time : n ≤ s*h) (size : 2*h*L ≤ T) (hi : i ≤ n) :
    massIf ps w (high X i T) * 2^h ≤ total ps w := by
  have pos : 0 < L := by omega
  apply Nat.le_of_mul_le_mul_right (c := (L*L)^i * L^T) _
    (Nat.mul_pos (Nat.pow_pos (Nat.mul_pos pos pos)) (Nat.pow_pos pos))
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _
    (two_power_ratio hb budget (Nat.le_trans hi time) size)) (law.tail_ratio hb hi T)

theorem abs_bound (ps : List α) (w : α → Nat) (X : Nat → α → Int) (i T : Nat) :
    massIf ps w (excursion X i T) ≤ massIf ps w (high X i T) +
    massIf ps w (high (fun j p => -X j p) i T) := by
  unfold massIf
  rw [← total_add]
  apply total_le
  intro p _
  simp only [excursion,high,decide_eq_true_eq]
  split <;> split <;> split <;> omega

theorem Centered.azuma (law : Centered ps w X n B) (hb : B < L)
    (budget : 2*s*(B*B) ≤ L*L) (time : n ≤ s*h) (size : 2*h*L ≤ T) (hi : i ≤ n) :
    massIf ps w (excursion X i T) * 2^h ≤ 2 * total ps w := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (abs_bound ps w X i T)) ?_
  rw [Nat.add_mul,Nat.two_mul]
  exact Nat.add_le_add (law.upper_tail hb budget time size hi)
    (law.neg.upper_tail hb budget time size hi)

#print axioms Centered.azuma
end QueensAzuma

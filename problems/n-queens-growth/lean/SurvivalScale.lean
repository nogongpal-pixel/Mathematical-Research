import SurvivalBudget
import SwitchCover

namespace QueensGreedy
open QueensGrowth QueensChain QueensOrient QueensGeometry QueensWalk
variable {k i : Nat} {c : Int} {f : Density k}

theorem sum_upper (hc : c=0 ∨ c=1) (hs : Strict f c) :
    sumW f ≤ 2*(k*f.D) := by
  have h : QueensChain.total (indices (2*k)) (load f c) ≤
      QueensChain.total (indices (2*k)) (fun _ => f.D) :=
    total_le fun d _ => Nat.le_of_lt (hs d)
  rw [load_sum hc,total_const,indices_length,Nat.mul_assoc,Nat.mul_assoc] at h
  omega

theorem uncovered (hi : i < steps k) : k ≤ (k-i)*(width k)^2 := by
  have h := Nat.mod_add_div k (width k*width k)
  have p : 0 < width k := by unfold width; omega
  have r := Nat.mod_lt k (Nat.mul_pos p p)
  have s := step_sum k
  have g : k < (width k*width k)*(loss k+1) := by
    unfold loss
    rw [Nat.mul_succ]
    omega
  rw [Nat.pow_two, Nat.mul_comm]
  exact Nat.le_trans (Nat.le_of_lt g) (Nat.mul_le_mul_left _ (by omega))

theorem capacity (hs : Strict f c) (hi : i < steps k) (e : Cell) :
    coefficient f ≤ width k ^ 8 * P f c i e := by
  have le := uncovered hi
  have aux (d) : k*f.D ≤ residual f c i d * width k ^ 2 := by
    have a := Nat.mul_le_mul_right f.D le
    have b : (k-i)*f.D ≤ residual f c i d := by
      rw [Nat.sub_mul]
      have h := Nat.mul_le_mul_left i (Nat.le_of_lt (hs d))
      unfold residual
      omega
    rw [Nat.mul_right_comm] at a
    exact Nat.le_trans a (Nat.mul_le_mul_right _ b)
  unfold coefficient P den
  rw [Nat.pow_two (k*f.D)]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left le 2)
    (Nat.mul_le_mul (aux (first e)) (aux (second c e)))) ?_
  rw [Nat.mul_pow, Nat.pow_two (width k ^ 2),
    show 8=2+2+2+2 by decide,Nat.pow_add, Nat.pow_add, Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem total_budget (hc : c=0 ∨ c=1) (hw : 8 ≤ width k) (hk : width k^20 ≤ k)
    (hs : Strict f c) (M : Nat) :
    steps k * sumW f * allowance (width k) M ≤ loss k * M * (k*f.D) := by
  have hw' := auxiliary hw hk (by decide : 2 ≤ 20)
  have b := half_floor (Nat.pow_pos (by omega : 0 < width k)) hw'
  have hh : steps k ≤ 2*(width k^2) * loss k := by
    rw [Nat.pow_two] at b ⊢
    exact Nat.le_trans (Nat.sub_le _ _) b
  have e : 4*(width k^2)*allowance (width k) M ≤ M :=
    Nat.mul_div_le M _
  refine Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul hh (sum_upper hc hs))) ?_
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (loss k) e))
  rw [show 4=2*2 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem early_mass (early : QueensSwitch.EarlyCover (law f c).paths (law f c).weight k)
    {bad : List Cell → Bool}
    (stop : ∀ p ∈ (law f c).paths, bad p → p.length < steps k) :
    QueensAzuma.massIf (law f c).paths (law f c).weight bad * k^2 ≤ (law f c).mass := by
  obtain ⟨events,few,good,cover⟩ := early
  let L := law f c
  let hit := QueensAzuma.Observation.hit L.paths L.weight
  have b : QueensAzuma.massIf L.paths L.weight bad ≤
      QueensChain.total events (fun e => QueensAzuma.massIf L.paths L.weight (hit e)) := by
    unfold QueensAzuma.massIf
    rw [interchange events]
    apply total_le
    intro p hp
    split
    · rename_i h
      obtain ⟨e,he,t⟩ := cover p hp (stop p hp h)
      have hh := term_le he (fun x => if hit x p then L.weight p else 0)
      rw [if_pos (show hit e p = true from t)] at hh
      exact hh
    exact Nat.zero_le _
  have pow : 2*k+1 ≤ 2^width k := by
    have p := Nat.lt_log2_self (n := k)
    unfold width
    rw [Nat.pow_succ]
    omega
  have budget : events.length * 2 * k^2 ≤ 2^(8*width k) := by
    have p : 2 ≤ 2^width k := by
      have : 0 < width k := by unfold width; omega
      exact Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) this)
    refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans few
      (Nat.pow_le_pow_left pow _)) p) (Nat.pow_le_pow_left (by omega : k ≤ 2^width k) _)) ?_
    rw [Nat.mul_comm 8, Nat.pow_mul, ← Nat.pow_succ, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide)
  have bound : QueensChain.total events (fun e => QueensAzuma.massIf L.paths L.weight (hit e)) *
      2^(8*width k) ≤ events.length * (2*L.mass) := by
    rw [← total_mul, ← total_const]
    apply total_le
    intro e he
    have v := good e he
    have pos := (QueensWalk.board_spec k c _ (QueensGreedy.stop f c) (score_pos f c)).pos
    exact QueensAzuma.tail_of_adapted pos v.adapted v.jump v.base v.budget v.time v.size
  apply Nat.le_of_mul_le_mul_right (c := 2^(8*width k)) _ (Nat.pow_pos (by decide))
  rw [Nat.mul_right_comm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _ b) bound)) ?_
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left L.mass budget)
  exact Nat.le_of_eq (by ac_rfl)

end QueensGreedy

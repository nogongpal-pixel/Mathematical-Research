import TrackData
import Gronwall

/-! From local drift estimates to a tail cover for premature stops. -/
namespace QueensTrack
open QueensGeometry QueensGrowth QueensAzuma QueensSwitch

variable {k : Nat} {m : Monitor k} {ps : List Path} {w : Path → Nat} {p : Path}

theorem mul_peak_le {α : Type} {xs : List α} {g : α → Nat} {D a : Nat}
    (h : ∀ x ∈ xs, D * g x ≤ a) : D * peak xs g ≤ a := by
  induction xs with
  | nil => simp [peak]
  | cons x xs ih =>
    change D * max (g x) (peak xs g) ≤ a
    rcases Nat.le_total (g x) (peak xs g) with t|t
    · rw [Nat.max_eq_right t]; exact ih fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [Nat.max_eq_left t]; exact h x List.mem_cons_self

theorem pred_sum (ps : List Path) (w : Path → Nat) (p : Path)
    {g : Signal} (hg : g ∈ m.signals) (j : Nat) :
    ((denominator ps w (steps k) : Int) * g (p.take j) -
      compensated ps w (steps k) (jump g) j p).natAbs ≤
    denominator ps w (steps k)*m.initial + ((List.range j).map (debit m ps w p)).sum := by
  induction j with
  | zero =>
    simp only [List.take_zero,compensated,Int.sub_zero,Int.natAbs_mul,Int.natAbs_ofNat,
      List.range_zero,List.map_nil,List.sum_nil,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (m.start g hg)
  | succ i ih =>
    have step := compensated_step ps w (steps k) (jump g) i p
    rw [jump, Int.mul_sub] at step
    have bound : (prediction ps w i (denominator ps w (steps k)) (jump g i) p).natAbs ≤
        debit m ps w p i := le_peak (fun x => (prediction ps w i (denominator ps w (steps k)) (jump x i) p).natAbs) hg
    rw [List.range_succ,List.map_append,QueensAMGM.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem quiet (hk : width k ^ 2 ≤ k) (pos : ∀ q ∈ ps, 0 < w q)
    (h : Controlled m ps w) (hp : p ∈ ps) (hl : p.length ≤ steps k)
    (miss : ¬ ∃ e ∈ tests m, Observation.hit ps w e p) : error m p ≤ ceiling m := by
  let D := denominator ps w (steps k)
  have bound (j : Nat) (hj : j ≤ p.length) :
      D * error m (p.take j) ≤ D * (m.offset+m.initial+m.T) +
        ((List.range j).map (debit m ps w p)).sum := by
    rw [error,Nat.mul_add, Nat.add_assoc m.offset,Nat.mul_add D m.offset,Nat.add_assoc]
    apply Nat.add_le_add_left
    apply mul_peak_le
    intro g hg
    have H : ¬ Observation.hit ps w (test m g j) p := fun he =>
      miss ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr
        ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩,he⟩
    simp only [Observation.hit,test,excursion,freeze_compensated,
      Nat.min_eq_right (Nat.le_trans hj hl),decide_eq_true_eq] at H
    have t := pred_sum ps w p hg j
    have z : ((D : Int) * g (p.take j)).natAbs = D * (g (p.take j)).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_ofNat]
    rw [Nat.mul_add]
    unfold D at *
    omega
  have ok := gronwall_steps (E := fun i => error m (p.take i))
    (denominator_pos pos (steps k)) hk hl bound (h.drift p hp)
  simp only [List.take_length] at ok
  exact ok

theorem early_of_control (hk : width k ^ 2 ≤ k) (pos : ∀ p ∈ ps, 0 < w p)
    (h : Controlled m ps w) : EarlyCover ps w k := by
  refine ⟨tests m, test_size m, ?_, ?_⟩
  · intro e he
    obtain ⟨g,hg,r⟩ := List.mem_flatMap.mp he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
    exact test_valid m ps w h hg j
  intro p hp short
  exact Classical.byContradiction fun miss =>
    Nat.not_lt_of_ge (quiet hk pos h hp (Nat.le_of_lt short) miss) (h.exit p hp short)

#print axioms early_of_control
end QueensTrack

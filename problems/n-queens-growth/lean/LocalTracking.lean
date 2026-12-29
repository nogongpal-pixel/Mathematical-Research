import TrackBound
import TrackedKernel

/-!
# Tracking certified by local checks on partial matchings

The monitor aborts before the next move when its error passes the
ceiling. The local hypotheses quantify over oriented packs only. They
do not mention a path law, a conditional expectation, or a tail event.
The exact score identity transports the drift estimate to each prefix,
where the finite concentration argument applies.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensCompletion QueensWalk QueensSwitch QueensGrowth
open QueensTrack (Monitor Signal Path jump error Controlled debit mul_peak_le early_of_control)
open QueensAzuma (denominator prediction)

variable {k i : Nat} {c : Int} {f : Density k} {plan : Plan k} {mon : Monitor k} {p : Path}

def halt (mon : Monitor k) (p : Path) := decide (QueensTrack.ceiling mon < error mon p)

def trimmed (f : Density k) (c : Int) (plan : Plan k) (mon : Monitor k) : Density k :=
  {f with monitor := fun p => halt mon p || (guarded f c plan).monitor p}

theorem trimmed_stop :
    stop (trimmed f c plan mon) c p = false ↔
      error mon p ≤ QueensTrack.ceiling mon ∧ stop (guarded f c plan) c p = false := by
  change ((halt mon p || (guarded f c plan).monitor p) ||
      decide (unit f * Z f c p < floorTerm f p.length * common f c p.length)) = false ↔
    error mon p ≤ QueensTrack.ceiling mon ∧
      ((guarded f c plan).monitor p ||
        decide (unit f * Z f c p < floorTerm f p.length * common f c p.length)) = false
  simp [halt,Bool.or_eq_false_iff,Nat.not_lt,and_assoc]

theorem trimmed_estimates (hc : c=0 ∨ c=1) (hk : 4 ≤ k) (hw : 8 ≤ width k)
    (size : width k ^ 20 ≤ k) (hs : Strict f c)
    (early : EarlyCover (law (trimmed f c plan mon) c).paths
      (law (trimmed f c plan mon) c).weight k) :
    Accuracy (trimmed f c plan mon) c ∧ Rare (trimmed f c plan mon) c := by
  let t := trimmed f c plan mon
  have strict : Strict t c := hs
  have guard : ∀ p, t.monitor p = false → tracking t c p = false :=
    fun p h => guarded_tracking f c plan p (Bool.or_eq_false_iff.mp h).2
  have hits := tracking_vertices (by omega) size (law_mass hk early) strict guard
  have drift := drift_of_local (stop := stop t c) (plan := plan) (score_pos t c)
    (fun p h => guarded_local f c plan p (trimmed_stop.mp h).2)
  exact ⟨accuracy_from_paths hc hk hw size strict early
    (fun _ hp _ hi => tracking_ready guard hp hi) (hazard_of_vertices hits),
    rare_from_paths hc plan early drift⟩

/-- Normalization of the legal moves before any monitor is applied. -/
def rawRule (f : Density k) (c : Int) : Rule Cell :=
  boardRule k c (score f c) (fun _ => false) (score_pos f c)

def LocalControl (f : Density k) (c : Int) (plan : Plan k) (mon : Monitor k) : Prop :=
  ∀ p : Path, Pack k c p → p.length < steps k → (∀ e ∈ p, e.1 < e.2) →
    error mon p ≤ QueensTrack.ceiling mon →
    stop (guarded f c plan) c p = false ∧
    (∃ e, e ∈ moves k c p) ∧
    (∀ g ∈ mon.signals, ∀ e ∈ moves k c p, (moveChange g p e).natAbs ≤ mon.B) ∧
    (∀ g ∈ mon.signals, (moveSum (rawRule f c) g p).natAbs * (k - p.length) ≤
      mon.C * (Z f c p * error mon p))

private theorem scale_prediction {D Z C E R : Nat} {u v : Int}
    (pos : 0 < Z) (eq : u * (Z:Int) = (D:Int) * v)
    (h : v.natAbs * R ≤ C * (Z*E)) :
    R * u.natAbs ≤ C * (D*E) := by
  have balance := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_ofNat,Int.natAbs_ofNat] at balance
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = D * (v.natAbs * R) := by rw [Nat.mul_assoc,balance]; ac_rfl
    _ ≤ D * (C * (Z*E)) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

private theorem prefix_control (h : LocalControl f c plan mon)
    (hp : p ∈ (law (trimmed f c plan mon) c).paths) (hi : i < p.length) :
    (∀ g ∈ mon.signals, (jump g i p).natAbs ≤ mon.B) ∧
    (∀ g ∈ mon.signals, (moveSum (rawRule f c) g (p.take i)).natAbs * (k-i) ≤
      mon.C * (Z f c (p.take i) * error mon (p.take i))) := by
  have step := board_step hp (List.getElem?_eq_getElem hi)
  have valid : p[i] ∈ moves k c (p.take i) := mem_boardMoves.mpr ⟨rfl,step.2⟩
  have bound := (board_spec k c _ _ (score_pos (trimmed f c plan mon) c)).len p hp
  have pack := board_pack hp
  have sub : Pack k c (p.take i) :=
    ⟨fun e he => pack.bounds e (List.mem_of_mem_take he),
      pack.apart.sublist (List.take_sublist i p)⟩
  have len : (p.take i).length = i := by rw [List.length_take,Nat.min_eq_left (by omega)]
  obtain ⟨_,_,change,drift⟩ := h (p.take i) sub (by omega)
    (fun e he => board_oriented hp e (List.mem_of_mem_take he)) (trimmed_stop.mp step.1).1
  constructor
  · intro g hg
    rw [jump,List.take_succ_eq_append_getElem hi]
    exact change g hg _ valid
  · rw [len] at drift
    exact drift

theorem controlled_of_local (h : LocalControl f c plan mon) :
    Controlled mon (law (trimmed f c plan mon) c).paths
      (law (trimmed f c plan mon) c).weight := by
  let t := trimmed f c plan mon
  let r := boardRule k c (score t c) (stop t c) (score_pos t c)
  have spec := board_spec k c (score t c) (stop t c) (score_pos t c)
  refine ⟨fun g hg p hp i hi => (prefix_control h hp hi).1 g hg,?_,?_⟩
  · intro p hp i hi
    have step := board_step hp (List.getElem?_eq_getElem hi)
    have beforeEnd : i < steps k := Nat.lt_of_lt_of_le hi (spec.len p hp)
    have valid : p[i] ∈ moves k c (p.take i) := mem_boardMoves.mpr ⟨rfl,step.2⟩
    have pos : 0 < Z f c (p.take i) :=
      Nat.lt_of_lt_of_le (score_pos f c _ _ step.2.1)
        (QueensChain.term_le valid (score f c (p.take i).length))
    have eq : boardMoves k c (stop t c) (p.take i) = moves k c (p.take i) := by
      have live : stop t c (p.take i) = false := step.1
      simp only [boardMoves,moves,live,Bool.false_eq_true,if_false]
    rw [Nat.mul_comm,debit]
    apply mul_peak_le
    intro g hg
    have rule := prediction_rule (K := steps k) (r := r) hp beforeEnd g
    dsimp only [r,boardRule,moveSum] at rule
    rw [eq] at rule
    exact scale_prediction pos rule ((prefix_control h hp hi).2 g hg)
  · intro p hp short
    apply Nat.lt_of_not_ge
    intro ok
    obtain ⟨go,⟨e,he⟩,_⟩ := h p (board_pack hp) short (board_oriented hp) ok
    have live : stop t c p = false := trimmed_stop.mpr ⟨ok,go⟩
    have empty : boardMoves k c (stop t c) p = [] := spec.stop p hp short
    have mem : e ∈ boardMoves k c (stop t c) p :=
      mem_boardMoves.mpr ⟨live,(mem_boardMoves.mp he).2⟩
    rw [empty] at mem
    contradiction

theorem estimates_of_local (hc : c=0 ∨ c=1) (hk : 4 ≤ k) (hw : 8 ≤ width k)
    (size : width k ^ 20 ≤ k) (hs : Strict f c) (h : LocalControl f c plan mon) :
    Accuracy (trimmed f c plan mon) c ∧ Rare (trimmed f c plan mon) c := by
  have small := Nat.le_trans (Nat.pow_le_pow_right (show 0 < width k by omega)
    (by decide : 2 ≤ 20)) size
  have spec := board_spec k c _ (stop (trimmed f c plan mon) c) (score_pos (trimmed f c plan mon) c)
  exact trimmed_estimates hc hk hw size hs (early_of_control small spec.pos (controlled_of_local h))

#print axioms trimmed_estimates
#print axioms controlled_of_local
#print axioms estimates_of_local
end QueensGreedy

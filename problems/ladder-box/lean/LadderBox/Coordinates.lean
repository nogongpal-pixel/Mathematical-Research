import LadderBox.Current
import Mathlib.Tactic.LinearCombination

/-! Exact global inversion on the open positive and strictly ordered domains. -/
noncomputable section
namespace LadderBox.Ordered
open Matrix Finset
open scoped Matrix
variable {n : ℕ}

def positive (n : ℕ) : Set (P n) := {p | (∀ i, 0 < p.1 i) ∧ (∀ i, 0 < p.2.1 i) ∧
  (∀ i, 0 < p.2.2.1 i) ∧ 0 < p.2.2.2}

def region (n : ℕ) : Set (P n) := {p | (StrictAnti p.1 ∧ ∀ i, 0 < p.1 i) ∧
  (StrictAnti p.2.1 ∧ ∀ i, 0 < p.2.1 i) ∧ (∀ i, 0 < p.2.2.1 i) ∧ 0 < p.2.2.2}

def encode (p : P n) : P n :=
  let r := voltage p.1 p.2.1 p.2.2.1 p.2.2.2
  (chainTail r p.1, chainTail r p.2.1, resistance p.2.2.1 r, r (Fin.last n) * p.2.2.2)

/-- R as a sum of the voltage increments. -/
def potential (A B h : V n) (τ : ℝ) : V n :=
  fun i => 1 + ∑ k : Fin (n+1) with k ≤ i, h k * (A k + B k + τ)

def recovered (A B h : V n) (τ : ℝ) : V n := fun i => (potential A B h τ i)⁻¹

def recoverEdges (h r : V n) : V n := fun i => (h i * prev r i * r i)⁻¹

def decode (p : P n) : P n :=
  let r := recovered p.1 p.2.1 p.2.2.1 p.2.2.2
  (gap p.1 / r, gap p.2.1 / r, recoverEdges p.2.2.1 r, p.2.2.2 / r (Fin.last n))

variable {a b c r A B h : V n} {d τ : ℝ}

theorem encode_maps : Set.MapsTo (encode (n := n)) (positive n) (region n) := by
  rintro ⟨a,b,c,d⟩ ⟨ha,hb,hc,hd⟩
  have hr := voltage_pos ha hb hc hd
  refine ⟨(gap_pos_iff _).mp ?_, (gap_pos_iff _).mp ?_, resistance_pos hc hr, mul_pos (hr _) hd⟩
  · intro i
    simp only [encode, gap_inv, Pi.mul_apply]
    exact mul_pos (hr _) (ha _)
  · intro i
    simp only [encode, gap_inv, Pi.mul_apply]
    exact mul_pos (hr _) (hb _)

theorem potential_pos (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (hh : ∀ i, 0 < h i) (ht : 0 < τ) (i) : 0 < potential A B h τ i :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ =>
    (mul_pos (hh j) (add_pos (add_pos (ha j) (hb j)) ht)).le)

theorem recovered_pos (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (hh : ∀ i, 0 < h i) (ht : 0 < τ) (i) : 0 < recovered A B h τ i :=
  inv_pos.mpr (potential_pos ha hb hh ht i)

theorem decode_maps : Set.MapsTo (decode (n := n)) (region n) (positive n) := by
  rintro ⟨A,B,h,t⟩ ⟨ha,hb,hh,ht⟩
  have hr := recovered_pos ha.2 hb.2 hh ht
  exact ⟨fun i => div_pos ((gap_pos_iff _).mpr ha i) (hr i),
    fun i => div_pos ((gap_pos_iff _).mpr hb i) (hr i),
    resistance_pos hh hr, div_pos ht (hr _)⟩

theorem edge_cancel (hc : ∀ i, 0 < c i) (hr : ∀ i, 0 < r i) :
    resistance (resistance c r) r = c := by
  funext i
  have hc' := (hc i).ne'
  have hr' := (hr i).ne'
  have hp := (prev_pos hr i).ne'
  simp only [resistance]
  field_simp

theorem decode_encode : Set.LeftInvOn (decode (n := n)) encode (positive n) := by
  rintro ⟨a,b,c,d⟩ ⟨ha,hb,hc,hd⟩
  change (∀ i, 0 < a i) at ha
  change (∀ i, 0 < b i) at hb
  change (∀ i, 0 < c i) at hc
  change 0 < d at hd
  let r := voltage a b c d
  have hr := voltage_pos ha hb hc hd
  have hs := voltage_spec ha hb hc hd
  have hh := resistance_pos hc hr
  have he : recovered (chainTail r a) (chainTail r b) (resistance c r) (r (Fin.last n) * d) = r := by
    funext i
    have hi := chain_reciprocal (fun i => (hr i).ne') (fun i => (hh i).ne')
      (factor_voltage hs) hs (Q_rows _ _ _ _) i
    exact congrArg Inv.inv hi.symm |>.trans (inv_inv _)
  change decode (chainTail r a, chainTail r b, resistance c r, r (Fin.last n) * d) = _
  simp only [decode, he, gap_inv]
  have hcancel (v : V n) : r * v / r = v := by
    funext i
    exact mul_div_cancel_left₀ _ (hr i).ne'
  rw [hcancel, hcancel, show recoverEdges (resistance c r) r = c from edge_cancel hc hr,
    mul_div_cancel_left₀ _ (hr _).ne']

theorem potential_increment (A B h : V n) (τ : ℝ) :
    potential A B h τ - prev (potential A B h τ) = fun i => h i * (A i + B i + τ) := by
  let y : V n := fun i => h i * (A i + B i + τ)
  have he : potential A B h τ = 1 + chainSum (n+1) *ᵥ y := by
    funext i
    simp [potential, chainSum, mulVec, dotProduct, ite_mul, sum_filter, y]
  have hp : prev (1 : V n) = 1 := by
    funext i
    cases i using Fin.cases <;> simp
  have ht : chainDiff (n+1) *ᵥ potential A B h τ = Pi.single 0 1 + y := by
    rw [he, mulVec_add, mulVec_mulVec, chainDiff_mul_sum, one_mulVec, diff_prev, hp,
      sub_self, zero_add]
  rw [diff_prev, add_comm (Pi.single 0 1)] at ht
  exact add_right_cancel ht

theorem current (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (hh : ∀ i, 0 < h i) (ht : 0 < τ) :
    let r := recovered A B h τ
    recoverEdges h r * (r - prev r) = -(A + B + fun _ => τ) := by
  intro r
  have hi : ∀ i, prev r i = (prev (potential A B h τ) i)⁻¹ := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ j => rw [prev_succ, prev_succ]; rfl
  funext i
  have hp := (potential_pos ha hb hh ht i).ne'
  have hq := (prev_pos (potential_pos ha hb hh ht) i).ne'
  have hk := (hh i).ne'
  have he := congrFun (potential_increment A B h τ) i
  simp only [Pi.sub_apply] at he
  simp only [Pi.mul_apply, Pi.sub_apply, recoverEdges, hi, Pi.neg_apply, Pi.add_apply]
  change (h i * (prev (potential A B h τ) i)⁻¹ * (potential A B h τ i)⁻¹)⁻¹ *
    ((potential A B h τ i)⁻¹ - (prev (potential A B h τ) i)⁻¹) = _
  field_simp
  linear_combination -he

theorem gap_const (t : ℝ) :
    gap (fun _ : Fin (n+1) => t) = Pi.single (Fin.last n) t := by
  funext i
  cases i using Fin.lastCases with
  | last => simp [gap_last]
  | cast j => simp [gap_cast]

theorem recovered_load (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (hh : ∀ i, 0 < h i) (ht : 0 < τ) :
    let r := recovered A B h τ
    let c := recoverEdges h r
    Q (gap A / r) (gap B / r) c (τ / r (Fin.last n)) *ᵥ r = Pi.single 0 (c 0) := by
  intro r c
  have hr : ∀ i, 0 < r i := recovered_pos ha hb hh ht
  have he : (gap A / r + gap B / r + Pi.single (Fin.last n) (τ / r (Fin.last n))) * r =
      gap (A + B + fun _ => τ) := by
    have hg : gap (A + B + fun _ => τ) = gap A + gap B + Pi.single (Fin.last n) τ := by
      rw [← gap_const, gap, gap, gap, gap, mulVec_add, mulVec_add]
    rw [hg]
    funext i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.div_apply, Pi.single_apply, add_mul,
      div_mul_cancel₀ _ (hr i).ne']
    by_cases hi : i = Fin.last n
    · subst i
      simp [div_mul_cancel₀ _ (hr _).ne']
    · simp [hi]
  have hc : c * (r - prev r) = -(A + B + fun _ => τ) := current ha hb hh ht
  rw [Q_load, hc, he, gap, mulVec_neg, ← gap, add_comm (-gap _), add_assoc, neg_add_cancel,
    add_zero]

theorem encode_decode : Set.LeftInvOn (encode (n := n)) decode (region n) := by
  rintro ⟨A,B,h,t⟩ ⟨ha,hb,hh,ht⟩
  change StrictAnti A ∧ ∀ i, 0 < A i at ha
  change StrictAnti B ∧ ∀ i, 0 < B i at hb
  change (∀ i, 0 < h i) at hh
  change 0 < t at ht
  let r := recovered A B h t
  have hr : ∀ i, 0 < r i := recovered_pos ha.2 hb.2 hh ht
  have hp := decode_maps (x := (A,B,h,t)) ⟨ha,hb,hh,ht⟩
  have hv : voltage (gap A / r) (gap B / r) (recoverEdges h r) (t / r (Fin.last n)) = r :=
    voltage_unique hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 (recovered_load ha.2 hb.2 hh ht)
  have htail (X : V n) : chainTail r (gap X / r) = X := by
    apply gap_injective
    rw [gap_inv]
    funext i
    exact mul_div_cancel₀ _ (hr i).ne'
  change encode (gap A / r, gap B / r, recoverEdges h r, t / r (Fin.last n)) = _
  simp only [encode, hv, htail]
  rw [show resistance (recoverEdges h r) r = h from edge_cancel hh hr,
    mul_div_cancel₀ _ (hr _).ne']

/-- Global bijection, including the one-site chain. -/
theorem encode_bijOn (n : ℕ) : Set.BijOn encode (positive n) (region n) :=
  ⟨encode_maps, decode_encode.injOn, fun y hy => ⟨decode y, decode_maps hy, encode_decode hy⟩⟩

theorem decode_bijOn (n : ℕ) : Set.BijOn decode (region n) (positive n) :=
  ⟨decode_maps, encode_decode.injOn, fun y hy => ⟨encode y, encode_maps hy, decode_encode hy⟩⟩

end LadderBox.Ordered

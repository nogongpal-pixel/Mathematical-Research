module

public import MirrorPeriods.IndexExtra.TopForm
public import MirrorPeriods.IndexExtra.PolynomialFields

/-!
# Regular top tensors on the free open set
-/

@[expose] public section
namespace MirrorPeriods.Index

/-- Tensors are evaluated in k blocks of projective tangent arguments. -/
abbrev TensorValues (n k : ℕ) :=
  ∀ x : Cone n, OffPairs x.coord → Blocks x k → ℂ

abbrev FieldBlocks (n k : ℕ) := Fin k → FieldFrame n

variable {n k : ℕ} {T : TensorValues n k}

noncomputable def fieldBlocksAt (F : FieldBlocks n k) (x : Cone n) : Blocks x k :=
  fun j i => (F j i).projected x

/-- The regularity test uses ordinary local polynomial fractions and evaluations
on regular tangent fields. It does not mention a preferred top form. -/
structure RegularTensor (T : TensorValues n k) : Prop where
  alternating : ∀ x hx, BlockAlternating (T x hx)
  regular : ∀ F : FieldBlocks n k, ∃ a : Cone n → ℂ, LocallyRegular a ∧
    ∀ x hx, a x = T x hx (fieldBlocksAt F x)

noncomputable def liftBlocks (hn : 2 ≤ n) (x : Cone n) (v : Blocks x k) : FieldBlocks n k :=
  fun j i => liftField hn x (v j i)

theorem fieldBlocksAt_lift (hn : 2 ≤ n) (x : Cone n) (v : Blocks x k) :
    fieldBlocksAt (liftBlocks hn x v) x = v := by
  funext j i
  exact liftField_projected hn x (v j i)

theorem regular_volumePower (hn : 2 ≤ n) (F : FieldBlocks n k) :
    RegularCoefficient (fun x => volumePower x (fieldBlocksAt F x)) := by
  exact regular_prod hn Finset.univ
    (f := fun j x => volume x (fun i => (F j i).projected x)) fun j => regular_volume hn (F j)

theorem RegularTensor.pointwise (h : RegularTensor T) (hn : 2 ≤ n) :
    ∃ a : Cone n → ℂ, ∀ x hx v, T x hx v = a x * volumePower x v := by
  apply Classical.axiomOfChoice (r := fun x c => ∀ hx v, T x hx v = c * volumePower x v)
  intro x
  by_cases hx : OffPairs x.coord
  · obtain ⟨c,hc,_⟩ := (h.alternating x hx).coefficient hn
    exact ⟨c,fun _ => hc⟩
  exact ⟨0,fun h' => (hx h').elim⟩

theorem RegularTensor.coefficient (h : RegularTensor T) (hn : 2 ≤ n) :
    ∃ a : Cone n → ℂ, RegularCoefficient a ∧
      ∀ x hx v, T x hx v = a x * volumePower x v := by
  obtain ⟨a,ha⟩ := h.pointwise hn
  refine ⟨a,?_,ha⟩
  apply regular_of_cover hn
  intro x _
  let F := liftBlocks hn x (fun _ : Fin k => tangentBasis hn x)
  refine ⟨_,regular_volumePower hn F,?_,?_⟩
  · rw [fieldBlocksAt_lift]
    exact volumePower_basis hn x k
  obtain ⟨b,hb,he⟩ := h.regular F
  apply (hb.regular hn).congr
  intro y hy
  rw [he y hy,ha y hy]

theorem regular_tensor_of_coefficient (hn : 2 ≤ n) {a : Cone n → ℂ}
    (ha : RegularCoefficient a) (h : ∀ x hx v, T x hx v = a x * volumePower x v) :
    RegularTensor T := by
  constructor
  · intro x hx
    rw [show T x hx = fun v => a x * volumePower x v from funext (h x hx)]
    exact block_volume _
  intro F
  exact ⟨_,(ha.mul (regular_volumePower hn F) hn).local hn,
    fun x hx => (h x hx _).symm⟩

theorem tensor_coeff_unique (hn : 2 ≤ n) {a b : Cone n → ℂ}
    (ha : ∀ x hx v, T x hx v = a x * volumePower x v)
    (hb : ∀ x hx v, T x hx v = b x * volumePower x v) :
    ∀ x : Cone n, OffPairs x.coord → a x = b x := by
  intro x hx
  apply mul_right_cancel₀ (volumePower_basis hn x k)
  rw [← ha x hx,← hb x hx]

/-- On the open cone the sheaf of these tensors is free of rank one.
In particular there is a unique regular coefficient in the full cone ring. -/
theorem regular_tensor_iff (hn : 2 ≤ n) : RegularTensor T ↔
    ∃! r : ConeRing n, ∀ x hx v, T x hx v = coneEval x r * volumePower x v := by
  constructor
  · intro h
    obtain ⟨a,ha,ht⟩ := h.coefficient hn
    obtain ⟨r,hr,_⟩ := ha.global hn
    have her (x : Cone n) (hx : OffPairs x.coord) (v : Blocks x k) :
        T x hx v = coneEval x r * volumePower x v := by
      rw [ht x hx,hr x hx]
    refine ⟨r,her,?_⟩
    intro s hs
    exact open_ext hn (tensor_coeff_unique (a := fun x => coneEval x s)
      (b := fun x => coneEval x r) hn hs her)
  rintro ⟨r,hr,_⟩
  exact regular_tensor_of_coefficient hn (regular_of_global r (fun _ _ => rfl)) hr

def GradingInvariant (T : TensorValues n k) : Prop :=
  ∀ x hx (z : ℂˣ) (v : Blocks x k),
    T (z • x) (OffPairs.scale hx z) (scaleBlocks z v) = T x hx v

def DiagonalInvariant (T : TensorValues n k) : Prop :=
  ∀ x hx (g : Diagonal n), project n g ∈ restricted n → ∀ v : Blocks x k,
    T (g • x) (OffPairs.linear hx g) (diagonalBlocks g v) = T x hx v

theorem RegularTensor.constant (h : RegularTensor T) (hn : 2 ≤ n) (hs : GradingInvariant T) :
    ∃! c : ℂ, ∀ x hx v, T x hx v = c * volumePower x v := by
  obtain ⟨a,ha,ht⟩ := h.coefficient hn
  have hi (x : Cone n) (hx : OffPairs x.coord) (z : ℂˣ) : a (z • x) = a x := by
    apply mul_right_cancel₀ (volumePower_basis hn x k)
    rw [← ht x hx,← hs x hx z,ht,scale_volumePower]
  obtain ⟨c,hc⟩ := regular_invariant_constant hn ha hi
  have hct (x : Cone n) (hx : OffPairs x.coord) (v : Blocks x k) :
      T x hx v = c * volumePower x v := by
    rw [ht x hx,hc x hx]
  refine ⟨c,hct,?_⟩
  intro b hb
  obtain ⟨x,hx⟩ := free_point hn
  exact tensor_coeff_unique (a := fun _ => b) (b := fun _ => c) hn hb hct x hx

end MirrorPeriods.Index

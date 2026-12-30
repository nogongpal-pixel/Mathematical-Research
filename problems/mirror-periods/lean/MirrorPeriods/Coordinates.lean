module

public import MirrorPeriods.Rows

/-!
# The monoid of exponents, in the two charts

The same integer shear, with opposite signs, gives the coordinate change
and its inverse. It acts on the full integer lattice, including the face
on which the original distinguished exponent is zero. The additive
decoding map and the bijection identify all relation-monoid coefficients.
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Rows
open MirrorPeriods.Lattice Variables

variable {α β ι : Type} [Fintype α] [DecidableEq α] [DecidableEq β]

def asInt : Exp α →+ (α → ℤ) where
  toFun k i := k i
  map_zero' := funext fun _ => Nat.cast_zero
  map_add' _ _ := funext fun _ => Nat.cast_add _ _

def toExp (m : α → ℤ) : Exp α := Finsupp.equivFunOnFinite.symm fun x => (m x).toNat

def shear (T : Finset α) (j : α) (d : ℤ) : (α → ℤ) →+ (α → ℤ) where
  toFun m := m + Pi.single j (d * ∑ i ∈ T, m i)
  map_zero' := by simp
  map_add' m l := by
    simp [sum_add_distrib, mul_add, Pi.single_add, add_add_add_comm]

def offset : Chart → ℤ
  | .naive => 0
  | .trueMap => 1

def decode (c : Chart) (ρ : α → β) (j : α) : Exp α →+ (α → ℤ) :=
  (shear (peers ρ j) j (-offset c)).comp asInt

def encode (c : Chart) (ρ : α → β) (j : α) (m : α → ℤ) : Exp α :=
  toExp (shear (peers ρ j) j (offset c) m)

def relation (v : α → ι → ℤ) : (α → ℤ) →+ (ι → ℤ) where
  toFun m := ∑ x, m x • v x
  map_zero' := by simp
  map_add' m l := by simp [add_smul, sum_add_distrib]

def weight (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) : Wt α ι :=
  (relation v).comp (decode c ρ j)

def inCone (c : Chart) (ρ : α → β) (j : α) (m : α → ℤ) : Prop :=
  match c with
  | .naive => ∀ i, 0 ≤ m i
  | .trueMap => (∀ i, i ≠ j → 0 ≤ m i) ∧ 0 ≤ ∑ i ∈ row ρ (ρ j), m i

omit [Fintype α] in
theorem shear_inv {j : α} {T : Finset α} (h : j ∉ T) (d : ℤ) (m : α → ℤ) :
    shear T j (-d) (shear T j d m) = m := by
  have hs : ∑ i ∈ T, shear T j d m i = ∑ i ∈ T, m i :=
    sum_congr rfl fun i hi => by
      simp [shear, Pi.single_eq_of_ne (show i ≠ j from fun e => h (e ▸ hi))]
  change shear T j d m + Pi.single j (-d * ∑ i ∈ T, shear T j d m i) = m
  rw [hs]
  simp [shear, neg_mul, Pi.single_neg]

omit [Fintype α] in
theorem shear_back {j : α} {T : Finset α} (h : j ∉ T) (d : ℤ) (m : α → ℤ) :
    shear T j d (shear T j (-d) m) = m := by
  simpa only [neg_neg] using shear_inv h (-d) m

theorem inCone_iff (c : Chart) (ρ : α → β) (j : α) (m : α → ℤ) :
    inCone c ρ j m ↔ ∀ i, 0 ≤ shear (peers ρ j) j (offset c) m i := by
  cases c with
  | naive => simp [inCone, offset, shear]
  | trueMap =>
    simp only [inCone, ← full_row ρ j, sum_insert (self_not_mem ρ j), offset, shear,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, one_mul, Pi.single_apply]
    grind only

omit [DecidableEq α] in
theorem asInt_toExp {m : α → ℤ} (h : ∀ i, 0 ≤ m i) : asInt (toExp m) = m :=
  funext fun i => Int.toNat_of_nonneg (h i)

theorem encode_decode (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    encode c ρ j (decode c ρ j k) = k := by
  rw [encode, decode, AddMonoidHom.comp_apply, shear_back (self_not_mem ρ j)]
  exact Finsupp.ext fun i => Int.toNat_natCast (k i)

theorem decode_encode (c : Chart) (ρ : α → β) (j : α) {m : α → ℤ} (h : inCone c ρ j m) :
    decode c ρ j (encode c ρ j m) = m := by
  rw [decode, AddMonoidHom.comp_apply, encode, asInt_toExp ((inCone_iff _ _ _ _).mp h),
    shear_inv (self_not_mem ρ j)]

theorem decode_mem (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    inCone c ρ j (decode c ρ j k) := by
  rw [inCone_iff, decode, AddMonoidHom.comp_apply, shear_back (self_not_mem ρ j)]
  exact fun i => Int.natCast_nonneg (k i)

def relationEquiv (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j : α) :
    {k : Exp α // weight c v ρ j k = 0} ≃
      {m : α → ℤ // relation v m = 0 ∧ inCone c ρ j m} where
  toFun k := ⟨decode c ρ j k, k.property, decode_mem c ρ j k⟩
  invFun m := ⟨encode c ρ j m, by
    rw [weight, AddMonoidHom.comp_apply, decode_encode c ρ j m.property.2, m.property.1]⟩
  left_inv k := Subtype.ext (encode_decode c ρ j k)
  right_inv m := Subtype.ext (decode_encode c ρ j m.property.2)

omit [DecidableEq β] in
theorem relation_single (v : α → ι → ℤ) (x : α) (a : ℤ) :
    relation v (Pi.single x a) = a • v x := by
  simp [relation, Pi.single_apply]

theorem decode_eq (c : Chart) (ρ : α → β) (j : α) (k : Exp α) :
    decode c ρ j k = asInt k + Pi.single j (-offset c * (count (peers ρ j) k : ℤ)) := by
  simp [decode, shear, asInt, count]

theorem weight_single (c : Chart) (v : α → ι → ℤ) (ρ : α → β) (j x : α) :
    weight c v ρ j (Finsupp.single x 1) =
      v x + (-offset c * (if x ∈ peers ρ j then 1 else 0)) • v j := by
  rw [weight, AddMonoidHom.comp_apply, decode_eq, map_add, relation_single]
  simp [count, relation, asInt, Finsupp.single_apply]

theorem weight_naive (v : α → ι → ℤ) (ρ : α → β) (j x : α) :
    weight .naive v ρ j (Finsupp.single x 1) = v x := by
  simp [weight_single, offset]

theorem weight_regular (c : Chart) (v : α → ι → ℤ) {ρ : α → β} {j x : α}
    (h : x ∉ peers ρ j) : weight c v ρ j (Finsupp.single x 1) = v x := by
  simp only [weight_single, ite_eq_right h, mul_zero, zero_smul, add_zero]

theorem weight_product (v : α → ι → ℤ) {ρ : α → β} {j x : α} (h : x ∈ peers ρ j) :
    weight .trueMap v ρ j (Finsupp.single j 1 + Finsupp.single x 1) = v x := by
  rw [map_add, weight_regular _ _ (self_not_mem ρ j), weight_single, ite_eq_left h]
  simp [offset]

theorem decode_naive (ρ : α → β) (j : α) (k : Exp α) :
    decode .naive ρ j k = asInt k := by simp [decode_eq, offset]

theorem decode_true (ρ : α → β) (j : α) (k : Exp α) :
    decode .trueMap ρ j k j = (k j:ℤ) - (count (peers ρ j) k : ℤ) := by
  simp [decode_eq, offset, asInt, sub_eq_add_neg]

theorem decode_other (c : Chart) (ρ : α → β) {j x : α} (h : x ≠ j) (k : Exp α) :
    decode c ρ j k x = (k x:ℤ) := by
  simp [decode_eq, Pi.single_eq_of_ne h, asInt]

theorem true_total (ρ : α → β) (j : α) (k : Exp α) :
    ∑ x ∈ row ρ (ρ j), decode .trueMap ρ j k x = (k j:ℤ) := by
  rw [← full_row ρ j, sum_insert (self_not_mem ρ j), decode_true]
  rw [sum_congr (rfl : peers ρ j = _) (fun x hx => decode_other _ _ (mem_peers.mp hx).1 k),
    count, Nat.cast_sum, sub_add_cancel]

end MirrorPeriods.Rows

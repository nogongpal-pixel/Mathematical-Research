import BlockLower
import Scale

/-!
# The leading logarithmic term on each admissible board order

For X counting either placements or pairings, `PowerBounds X` is the
integer-power formulation of log X(k) = k log k + O(k). Taking logs in
`LeadingQuarter c X` bounds log X(k) / (q log q) between (1−1/m)/4 and
1/4 for each positive integer m and all sufficiently large q = 4k+1−c.

The final statements are conditional on `ToroidalLower`, the one external
counting input. They make no claim about the linear term in log X(k).
-/
namespace QueensBlocks
open QueensGrowth

def PowerBounds (X : Nat → Nat) : Prop :=
  ∃ D : Nat, ∀ k ≥ 4, k^k ≤ D^k * X k ∧ X k ≤ (4*k)^k

def LeadingQuarter (c : Int) (X : Nat → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N, ∀ k ≥ N,
    let q := orderNat k c
    q^(m*q) ≤ q^q * (X k)^(4*m) ∧ (X k)^(4*m) ≤ q^(m*q)

variable {c : Int} {X : Nat → Nat}

theorem power_of_between (h : ToroidalLower) (hc : c = 0 ∨ c = 1)
    (lo : ∀ k, Bcap k ≤ X k) (hi : ∀ k, X k ≤ A k c) : PowerBounds X := by
  obtain ⟨D,hD⟩ := capped_power h
  refine ⟨D,fun k hk => ⟨Nat.le_trans (hD k hk) (Nat.mul_le_mul_left _ (lo k)),?_⟩⟩
  exact Nat.le_trans (hi k) (board_sandwich hc hk ((counts_iff hc _).mpr rfl)).2.2.2

private theorem B_le_A (k : Nat) (c : Int) : B k c ≤ A k c := by
  rw [factor]
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

theorem power_bounds (h : ToroidalLower) (hc : c = 0 ∨ c = 1) :
    PowerBounds Bcap ∧ PowerBounds (fun k => B k c) ∧
    PowerBounds (fun k => A k c / 2^k) ∧ PowerBounds (fun k => A k c) := by
  have lo := fun k => Bcap_le k hc
  have hi := fun k => B_le_A k c
  have mix := fun k => Nat.le_trans (lo k) (hi k)
  simp only [exact_scaled]
  exact ⟨power_of_between h hc (fun _ => Nat.le_refl _) mix, power_of_between h hc lo hi,
    power_of_between h hc lo hi, power_of_between h hc mix (fun _ => Nat.le_refl _)⟩

private theorem quarter_bound {k D a m q : Nat} (m₀ : m ≤ k) (q₀ : 4*k ≤ q) (q₁ : q ≤ 4*k+1)
    (large : (5*D)^(4*m) ≤ k) (hk : 4 ≤ k) (lo : k^k ≤ D^k * a) (hi : a ≤ (4*k)^k) :
    q^(m*q) ≤ q^q * a^(4*m) ∧ a^(4*m) ≤ q^(m*q) := by
  have pq : 0 < q := by omega
  have total : k*(4*m) = m*(4*k) := by ac_rfl
  constructor
  · have h : q^k ≤ (5*D)^k * a := by
      calc
        _ ≤ (5*k)^k := Nat.pow_le_pow_left (by omega) _
        _ = 5^k * k^k := Nat.mul_pow _ _ _
        _ ≤ 5^k * (D^k * a) := Nat.mul_le_mul_left _ lo
        _ = _ := by rw [Nat.mul_pow 5, Nat.mul_assoc]
    calc
      q^(m*q) ≤ q^(m*(4*k+1)) := Nat.pow_le_pow_right pq (Nat.mul_le_mul_left _ q₁)
      _ = q^m * (q^k)^(4*m) := by
        rw [← Nat.pow_mul, total, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ q^m * ((5*D)^k * a)^(4*m) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = q^m * ((5*D)^(4*m))^k * a^(4*m) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k, Nat.pow_mul, Nat.mul_assoc]
      _ ≤ q^m * q^k * a^(4*m) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ ≤ q^q * a^(4*m) := by
        rw [← Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pq (by omega))
  · calc
      _ ≤ (q^k)^(4*m) := Nat.pow_le_pow_left (Nat.le_trans hi (Nat.pow_le_pow_left q₀ _)) _
      _ ≤ q^(m*q) := by
        rw [← Nat.pow_mul,total]
        exact Nat.pow_le_pow_right pq (Nat.mul_le_mul_left _ q₀)

theorem leading_of_power (hc : c = 0 ∨ c = 1) (p : PowerBounds X) : LeadingQuarter c X := by
  obtain ⟨D,hD⟩ := p
  intro m _
  refine ⟨max 4 (max m ((5*D)^(4*m))), ?_⟩
  intro k hk
  have h : 4 ≤ k := by omega
  exact quarter_bound (by omega) (by unfold orderNat; omega) (by unfold orderNat; omega)
    (by omega) h (hD k h).1 (hD k h).2

/-- The bounded common family, pairings, scaled placement count and raw
placement count have the same leading logarithmic coefficient. -/
theorem leading_quarter (h : ToroidalLower) (hc : c = 0 ∨ c = 1) :
    LeadingQuarter c Bcap ∧ LeadingQuarter c (fun k => B k c) ∧
    LeadingQuarter c (fun k => A k c / 2^k) ∧ LeadingQuarter c (fun k => A k c) := by
  obtain ⟨cap,b,scaled,a⟩ := power_bounds h hc
  exact ⟨leading_of_power hc cap,leading_of_power hc b,
    leading_of_power hc scaled,leading_of_power hc a⟩

#print axioms leading_quarter
end QueensBlocks

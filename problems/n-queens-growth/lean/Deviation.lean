import BoardWalk

/-!
# Deterministic transfer from target masses to observed event masses

Let D be the common denominator of an ideal array r, and M the total
weight of a stopped law. Only the positive part of r M - observed D
can worsen a lower bound on a product of ratios at least one. If these
deficits sum to at most loss(k) M D, polynomially bounded ratios cost
at most a factor 2^(k/4) after taking the required power.
-/
namespace QueensWalk
open QueensGeometry QueensOrient QueensChain QueensPerm QueensMass
open QueensUpper (power_product)
open QueensGrowth (steps target loss width le_pow_cancel pow_flip)

def weightedProduct (k : Nat) (r a : Nat → Cell → Nat) :=
  mult (List.range k) (fun i => mult (grid k) (fun e => a i e ^ r i e))

def deficit (k : Nat) (L : Law Cell) (D : Nat) (r : Nat → Cell → Nat) :=
  total (List.range k) (fun i => total (grid k) (fun e =>
    r i e * L.mass - eventMass L.paths L.weight i e * D))

private theorem point_deficit {x y H : Nat} (low : y ≤ x) (high : x ≤ y*H) (s t : Nat) :
    x^s * y^t ≤ y^s * x^t * H^(s-t) := by
  by_cases le : s ≤ t
  · rw [Nat.sub_eq_zero_of_le le,Nat.pow_zero,Nat.mul_one]
    have eq : t = s + (t-s) := by omega
    rw [eq,Nat.pow_add y,Nat.pow_add x]
    calc
      _ = (x^s * y^s) * y^(t-s) := by ac_rfl
      _ ≤ (x^s * y^s) * x^(t-s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low _)
      _ = _ := by ac_rfl
  · have eq : s = t + (s-t) := by omega
    calc
      _ = (x^t * y^t) * x^(s-t) := by rw [← Nat.mul_right_comm,← Nat.pow_add,← eq]
      _ ≤ (x^t * y^t) * (y*H)^(s-t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
      _ = (y^t * y^(s-t)) * x^t * H^(s-t) := by rw [Nat.mul_pow]; ac_rfl
      _ = _ := by rw [← Nat.pow_add,← eq]

variable {k m D : Nat} {c : Int} {L : Law Cell} {r a b : Nat → Cell → Nat}

theorem product_deficit (L : Law Cell) (D : Nat) (r : Nat → Cell → Nat)
    {H : Nat} (bounds : ∀ i < k, ∀ e ∈ grid k, b i e ≤ a i e ∧ a i e ≤ b i e * H) :
    weightedProduct k r a ^ L.mass * eventProduct L.paths L.weight k (grid k) b ^ D ≤
    weightedProduct k r b ^ L.mass * eventProduct L.paths L.weight k (grid k) a ^ D *
      H ^ deficit k L D r := by
  unfold weightedProduct eventProduct deficit
  simp only [← power_product, ← mult_power, ← mult_mul]
  apply mult_mono
  intro i hi
  apply mult_mono
  intro e he
  obtain ⟨low,high⟩ := bounds i (List.mem_range.mp hi) e he
  simp only [← Nat.pow_mul]
  exact point_deficit low high _ _

theorem loss_quarter (hk : 2^(192*m) ≤ k) :
    (((2*k)^6)^(loss k))^(8*m) ≤ 2^(k/4) := by
  have hk' : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk)
  have hw : 192*m ≤ width k := Nat.le_trans ((Nat.le_log2 hk').mpr hk) (Nat.le_add_right _ _)
  have h : 2*k ≤ 2^width k := by
    have p := Nat.lt_log2_self (n := k)
    unfold width
    rw [Nat.pow_succ]
    omega
  have e : width k * 6 * loss k * (8*m) * 4 ≤ k := by
    calc
      _ = loss k * (width k * (192*m)) := by rw [show (192:Nat) = 6*8*4 by rfl]; ac_rfl
      _ ≤ loss k * (width k * width k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw)
      _ ≤ k := Nat.div_mul_le_self _ _
  refine Nat.le_trans
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h 6) (loss k)) (8*m)) ?_
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem loss_budget {E M : Nat} (hk : 2^(192*m) ≤ k) (err : E ≤ loss k * M * D) :
    ((2^(k/4)*(2^k)^(8*m))^D)^M * (((2*k)^6)^E)^(8*m) ≤
    ((2^(k/2)*(2^k)^(8*m))^D)^M := by
  have pos : 0 < k := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hk
  have bound : (((2*k)^6)^E)^(8*m) ≤ ((2^(k/4))^D)^M := by
    refine Nat.le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right
      (Nat.pow_pos (show 0 < 2*k by omega)) err) _) ?_
    rw [Nat.pow_mul _ (loss k * M),Nat.pow_mul _ (loss k),
        pow_flip _ D (8*m),pow_flip _ M (8*m),pow_flip _ M D]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (loss_quarter hk) _) _
  refine Nat.le_trans (Nat.mul_le_mul_left _ bound) ?_
  rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.mul_right_comm (2^(k/4)), ← Nat.pow_add]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by omega))) _) _

private theorem transfer {P Q R A B U V H d M : Nat} (hd : 0 < D) (pos : 0 < B)
    (ideal : P^D * B^d ≤ Q^D * A^d)
    (dist : A^M * V^D ≤ B^M * U^D * H)
    (budget : (Q^D)^M * H^d ≤ (R^D)^M) :
    P^M * V^d ≤ R^M * U^d := by
  apply le_pow_cancel hd
  rw [Nat.mul_pow, Nat.mul_pow (R^M), pow_flip P, pow_flip R, pow_flip V, pow_flip U]
  apply Nat.le_of_mul_le_mul_right (c := (B^M)^d) _ (Nat.pow_pos (Nat.pow_pos pos))
  calc
    _ = (P^D * B^d)^M * (V^D)^d := by rw [Nat.mul_pow, pow_flip B d]; ac_rfl
    _ ≤ (Q^D * A^d)^M * (V^D)^d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ideal _)
    _ = (Q^D)^M * (A^M * V^D)^d := by
      rw [Nat.mul_pow, Nat.mul_pow (A^M), pow_flip A d]; ac_rfl
    _ ≤ (Q^D)^M * (B^M * U^D * H)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dist _)
    _ = ((Q^D)^M * H^d) * ((B^M)^d * (U^D)^d) := by
      rw [Nat.mul_pow, Nat.mul_pow (B^M)]; ac_rfl
    _ ≤ (R^D)^M * ((B^M)^d * (U^D)^d) := Nat.mul_le_mul_right _ budget
    _ = _ := by ac_rfl

theorem event_at {P : Nat} (hd : 0 < D) (hk : 2^(192*m) ≤ k)
    (den : ∀ i < k, ∀ e ∈ grid k, 0 < b i e)
    (rangeBound : ∀ i < k, ∀ e ∈ grid k, b i e ≤ a i e ∧ a i e ≤ b i e * (2*k)^6)
    (err : deficit k L D r ≤ loss k * L.mass * D)
    (ideal : (P * fact (steps k) ^ (8*m))^D * weightedProduct k r b ^ (8*m) ≤
      (2^(k/4)*(2^k)^(8*m))^D * weightedProduct k r a ^ (8*m)) :
    (P * fact (steps k) ^ (8*m)) ^ L.mass *
       eventProduct L.paths L.weight k (grid k) b ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ L.mass *
       eventProduct L.paths L.weight k (grid k) a ^ (8*m) := by
  have pos : 0 < weightedProduct k r b := mult_pos fun i hi =>
    mult_pos fun e he => Nat.pow_pos (den i (List.mem_range.mp hi) e he)
  exact transfer hd pos ideal (product_deficit L D r rangeBound) (loss_budget hk err)

theorem event_of_deficit (hd : 0 < D) (hk : 2^(192*m) ≤ k)
    (den : ∀ i < k, ∀ e ∈ grid k, 0 < b i e)
    (rangeBound : ∀ i < k, ∀ e ∈ grid k, b i e ≤ a i e ∧ a i e ≤ b i e * (2*k)^6)
    (err : deficit k L D r ≤ loss k * L.mass * D)
    (ideal : (target k c m * fact (steps k) ^ (8*m))^D * weightedProduct k r b ^ (8*m) ≤
      (2^(k/4)*(2^k)^(8*m))^D * weightedProduct k r a ^ (8*m)) :
    (target k c m * fact (steps k) ^ (8*m)) ^ L.mass *
       eventProduct L.paths L.weight k (grid k) b ^ (8*m) ≤
    (2^(k/2) * (2^k)^(8*m)) ^ L.mass *
       eventProduct L.paths L.weight k (grid k) a ^ (8*m) := by
  have pos : 0 < weightedProduct k r b := mult_pos fun i hi =>
    mult_pos fun e he => Nat.pow_pos (den i (List.mem_range.mp hi) e he)
  exact transfer hd pos ideal (product_deficit L D r rangeBound) (loss_budget hk err)

#print axioms event_of_deficit
end QueensWalk

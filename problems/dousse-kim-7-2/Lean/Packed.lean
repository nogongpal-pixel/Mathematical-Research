import BatchCert
namespace DK72.Packed

/-- The coefficient of degree d, extracted in fixed-width blocks. -/
def digit (x d : Nat) := x / base^d % base

theorem every_spec {p : Nat → Bool} {a : Nat} (h : every p a = true)
    {i : Nat} (hi : i < a) : p i = true := by
  induction a with
  | zero => omega
  | succ a ih =>
    exact if e : i = a then e.symm ▸ (Bool.and_eq_true_iff.mp
      (show (p a && every p a) = true from h)).1
      else ih (Bool.and_eq_true_iff.mp (show (p a && every p a) = true from h)).2 (by omega)

theorem row_rec (m n : Nat) :
    row (m+1) (n+1) = row (m+1) n + base^(n+1)*(row m (n+1)+row m n) := by
  change _ + ((_ + _) <<< (248 * (n+1))) = _
  rw [Nat.shiftLeft_eq, Nat.pow_mul, Nat.mul_comm _ ((2^248)^(n+1))] <;> rfl

theorem mass_rec (m n : Nat) :
    mass (m+1) (n+1) = mass (m+1) n + (mass m (n+1)+mass m n) := by
  change mass (m+1) n + ((mass m (n+1)+mass m n) <<< (0 * (n+1))) = _
  simp

theorem mass_le_left (m n : Nat) : mass m n ≤ mass (m+1) n := by
  cases n with
  | zero => cases m <;> exact Nat.le_refl 1
  | succ n => rw [mass_rec] <;> omega

theorem mass_le_right (m n : Nat) : mass m n ≤ mass m (n+1) := by
  cases m with
  | zero => exact Nat.le_refl 1
  | succ m => rw [mass_rec (m) n] <;> omega

private theorem mono {p : Nat → Nat} (step : ∀ i, p i ≤ p (i+1)) {m n : Nat}
    (h : m ≤ n) : p m ≤ p n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (step _)

theorem mass_bound {m n : Nat} (hm : m ≤ 99) (hn : n ≤ 99) : mass m n < base :=
  Nat.lt_of_le_of_lt (Nat.le_trans (mono (p := fun j => mass j n)
    (fun j => mass_le_left j n) hm) (mono (mass_le_right 99) hn)) mass99

theorem split_digit {x y : Nat} (h : x % base + y % base < base) :
    (x+y) % base = x % base + y % base ∧ (x+y) / base = x / base + y / base := by
  have e : x+y = (x % base + y % base) + base * (x / base + y / base) :=
    by rw [Nat.mul_add, Nat.add_add_add_comm, Nat.mod_add_div x, Nat.mod_add_div y]
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h,
    Nat.add_mul_div_left _ _ (by decide : 0 < base), Nat.div_eq_of_lt h, Nat.zero_add] <;> trivial

theorem no_carry (x y : Nat) (h : ∀ j, digit x j + digit y j < base) (d : Nat) :
    digit (x+y) d = digit x d + digit y d := by
  have q : ∀ j, (x+y)/base^j = x/base^j + y/base^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => simp only [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih] <;>
        exact (split_digit (h j)).2
  exact (congrArg (· % base) (q d)).trans (split_digit (h d)).1

theorem digit_shift (x a d : Nat) :
    digit (base^a * x) d = if a ≤ d then digit x (d-a) else 0 := by
  unfold digit
  split
  · next h =>
    have eq : base^d = base^a * base^(d-a) := by rw [← Nat.pow_add, Nat.add_sub_of_le h]
    rw [eq, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide : 0 < base))]
  · next h =>
    have eq : base^a = base^d * (base * base^(a-d-1)) :=
      by rw [← Nat.pow_succ', ← Nat.pow_add, show d+(a-d-1+1)=a by omega]
    rw [eq, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < base)),
      Nat.mul_assoc, Nat.mul_mod_right]

def Good (m n : Nat) : Prop :=
  ∀ d, digit (row m n) d = F m n d ∧ digit (row m n) d ≤ mass m n

theorem first : ∀ d, digit 1 d = (if d = 0 then 1 else 0) := by
  intro d
  cases d with
  | zero => decide
  | succ d =>
    have a : 1 < base^(d+1) :=
      Nat.lt_of_lt_of_le (show 1 < base^1 by decide)
        (Nat.pow_le_pow_right (by decide : 0 < base) (by omega))
    simp [digit, Nat.div_eq_of_lt a]

theorem edge (m n : Nat) (h : m = 0 ∨ n = 0) : Good m n := by
  rintro d
  rcases h with rfl | rfl
  · change digit 1 d = _ ∧ digit 1 d ≤ 1
    rw [first, F] <;> split <;> omega
  · cases m <;> change digit 1 d = _ ∧ digit 1 d ≤ 1 <;> rw [first, F] <;> split <;> omega

theorem join (m n : Nat) (hb : mass (m+1) (n+1) < base)
    (a : Good (m+1) n) (b : Good m (n+1)) (c : Good m n) : Good (m+1) (n+1) := by
  rw [mass_rec] at hb
  have bc := no_carry (row m (n+1)) (row m n)
    (fun j => Nat.lt_of_le_of_lt (Nat.add_le_add (b j).2 (c j).2)
      (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hb))
  have extra (j : Nat) :
      digit (base^(n+1)*(row m (n+1)+row m n)) j ≤ mass m (n+1)+mass m n := by
    rw [digit_shift, bc] <;> split <;> first | exact Nat.add_le_add (b _).2 (c _).2 | exact Nat.zero_le _
  have all := no_carry (row (m+1) n) _
    (fun j => Nat.lt_of_le_of_lt (Nat.add_le_add (a j).2 (extra j)) hb)
  intro d
  rw [row_rec, all, mass_rec]
  exact ⟨by rw [digit_shift, bc, (a _).1, (b _).1, (c _).1, F],
    Nat.add_le_add (a d).2 (extra d)⟩

theorem rows_good : ∀ m n : Nat, m ≤ 99 → n ≤ 99 → Good m n
  | 0, n, _, _ => edge _ _ (Or.inl rfl)
  | _+1, 0, _, _ => edge _ _ (Or.inr rfl)
  | m+1, n+1, hm, hn => join m n (mass_bound hm hn)
      (rows_good (m+1) n hm (by omega)) (rows_good m (n+1) (by omega) hn)
      (rows_good m n (by omega) (by omega))
termination_by m n => m+n

theorem row_digit (m n : Nat) (hm : m ≤ 99) (hn : n ≤ 99) (d : Nat) :
    digit (row m n) d = F m n d := (rows_good m n hm hn d).1

theorem read_strip (m n i : Nat) (h : i < m+3) :
    (strip m n >>> (248*i)) % base = digit (row m n) (m*n/2+i) := by
  simp only [strip, digit, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow, base, Nat.pow_mul]
  rw [show m+3 = i+((m+3)-i) by omega, Nat.pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (show 2^248 ∣ (2^248:Nat)^(m+3-i) by simpa only [Nat.pow_one] using Nat.pow_dvd_pow (2^248) (show 1 ≤ m+3-i by omega)),
    Nat.div_div_eq_div_mul, Nat.pow_add]

theorem adjacent_spec (m n i : Nat) (hi : i < m/2)
    (h : adjacent (strip m n >>> (248*i)) = true) :
    let f := digit (row m n)
    let d := m*n/2+i+1
    f (d-1) + f (d+1) ≤ 2 * f d := by
  simp only [adjacent, decide_eq_true_eq, ← Nat.shiftRight_add,
    show 248*i+496=248*(i+2) by omega, show 248*i+248=248*(i+1) by omega,
    read_strip m n i (by omega), read_strip m n (i+1) (by omega), read_strip m n (i+2) (by omega),
    ← Nat.add_assoc] at h
  exact h

theorem square_central (m n : Nat) (hm : m ≤ n) (hn : n ≤ 99) : Central m n := by
  intro d lo up
  have H := every_spec (every_spec check100 (i := m) (by omega)) (i := n) (by omega)
  simp only [show ¬n < m by omega, decide_false, Bool.false_or] at H
  have J := every_spec H (i := d-1-m*n/2) (by omega)
  simp only [show m*n/2 + (d-1-m*n/2) + 1 = d by omega, Nat.not_le.mpr up, decide_false, Bool.false_or] at J
  simpa only [show m*n/2 + (d-1-m*n/2) + 1 = d by omega, row_digit m n (Nat.le_trans hm hn) hn]
    using adjacent_spec m n _ (by omega) J

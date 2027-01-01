/-
**Model ID:** GPT-6 (exact ID unavailable)

Hsu–Yao 2607.28507v2, §7. Numerical lemmas for the split group
Gₘ × SL₂ × SL₂ and the two weight strings of radii 1 and 2.
The inputs to this file are integer valuations and Cartan exponents.
-/
namespace BKN.Bounds

/-- Dominant Cartan condition for integral representation coordinates. -/
def Inside (d i j : Nat) : Prop := 2 * i + j ≤ 2 * d

/-- Signed torus exponents must belong to the cone whenever the Cartan
exponents dominate their absolute values, as for upper triangular matrices. -/
theorem support {d i j : Nat} {a b : Int} (h : Inside d i j)
    (ha : a.natAbs ≤ i) (hb : b.natAbs ≤ j) :
    2 * a.natAbs + b.natAbs ≤ 2 * d :=
  Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 ha) hb) h

private theorem noRoom {n k : Nat} (h : n + k ≤ n) : k = 0 :=
  match k with
  | 0 => rfl
  | c + 1 => False.elim
      (Nat.not_succ_le_self n (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n c)) h))

/-- For nonnegative diagonal valuations a,b use the order u·t.
The quantities x,y are the pole orders of the upper unipotent parameters,
truncated at zero. On a boundary face both parameters must be integral. -/
theorem boundary (d a b x y : Nat) (h : 2 * a + b = 2 * d) :
    Inside d (a + x) (b + y) ↔ x = 0 ∧ y = 0 :=
  let eq : 2 * (a + x) + (b + y) = 2 * d + (2 * x + y) :=
    calc
      _ = 2 * a + 2 * x + (b + y) :=
        congrArg (· + (b + y)) (Nat.mul_add 2 a x)
      _ = 2 * a + b + (2 * x + y) := Nat.add_add_add_comm _ _ _ _
      _ = _ := congrArg (· + (2 * x + y)) h
  ⟨fun hi =>
    let z : 2 * x + y = 0 := noRoom (Nat.le_trans (Nat.le_of_eq eq.symm) hi)
    let xx := (Nat.two_mul x).symm.trans (Nat.eq_zero_of_add_eq_zero_right z)
    ⟨Nat.eq_zero_of_add_eq_zero_left xx, Nat.eq_zero_of_add_eq_zero_left z⟩,
   fun ⟨hx, hy⟩ => hx.symm ▸ hy.symm ▸ Nat.le_of_eq h⟩

theorem firstRay (d x y : Nat) :
    Inside d (d + x) (0 + y) ↔ x = 0 ∧ y = 0 :=
  boundary d d 0 x y rfl

theorem secondRay (d x y : Nat) :
    Inside d (0 + x) (2 * d + y) ↔ x = 0 ∧ y = 0 :=
  boundary d 0 (2 * d) x y (Nat.zero_add _)


/-- The dominant generators (1,i,0), 0 ≤ i ≤ 1 and (2,i,1), 0 ≤ i ≤ 2.
Independent Weyl sign changes recover the signed semigroup. -/
inductive Generated : Nat → Nat → Nat → Prop where
  | origin : Generated 0 0 0
  | one {k l m i} : Generated k l m → i ≤ 1 → Generated (k + 1) (l + i) m
  | two {k l m i} : Generated k l m → i ≤ 2 → Generated (k + 2) (l + i) (m + 1)

private theorem row : ∀ k l : Nat, l ≤ k → Generated k l 0
  | 0, _, h => (Nat.eq_zero_of_le_zero h).symm ▸ Generated.origin
  | k + 1, 0, _ => Generated.one (row k 0 (Nat.zero_le k)) (Nat.zero_le 1)
  | k + 1, l + 1, h => Generated.one (row k l (Nat.le_of_succ_le_succ h)) (Nat.le_refl 1)

private theorem layer : ∀ m k l : Nat, l ≤ k → 2 * m ≤ k → Generated k l m
  | 0, k, l, h, _ => row k l h
  | _ + 1, 0, _, _, h =>
    False.elim (Nat.not_succ_le_self 0 (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) h))
  | _ + 1, 1, _, _, h =>
    False.elim (Nat.not_succ_le_self 1 (Nat.le_trans
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h))
  | m + 1, k + 2, 0, _, h =>
    Generated.two (layer m k 0 (Nat.zero_le k)
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.zero_le 2)
  | m + 1, k + 2, 1, _, h =>
    Generated.two (layer m k 0 (Nat.zero_le k)
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.le_succ 1)
  | m + 1, k + 2, l + 2, e, h =>
    Generated.two (layer m k l (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ e))
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))) (Nat.le_refl 2)

/-- The generators span every integral point of the dominant dual cone. -/
theorem dual (k l m : Nat) : Generated k l m ↔ l ≤ k ∧ 2 * m ≤ k :=
  ⟨fun h => Generated.rec (motive := fun a b c _ => b ≤ a ∧ 2 * c ≤ a)
      ⟨Nat.le_refl _, Nat.le_refl _⟩
      (fun _ hi ih => ⟨Nat.add_le_add ih.1 hi, Nat.le.step ih.2⟩)
      (fun _ hi ih => ⟨Nat.add_le_add ih.1 hi, Nat.add_le_add ih.2 (Nat.le_refl _)⟩)
      h,
    fun ⟨e,f⟩ => layer m k l e f⟩


/-- The entry bounds for z·Symʳ(g₁) and z²·Symʳ(g₁)⊗g₂. -/
def IntegralEntries (d i j : Nat) : Prop :=
  (∀ r : Nat, r ≤ 1 → i * r ≤ d) ∧ (∀ r : Nat, r ≤ 2 → i * r + j ≤ 2 * d)

theorem integral_iff (d i j : Nat) : IntegralEntries d i j ↔ Inside d i j :=
  ⟨fun h => Nat.le_trans (Nat.le_of_eq (congrArg (· + j) (Nat.mul_comm 2 i)))
      (h.2 2 (Nat.le_refl 2)),
    fun h =>
      let hi : i ≤ d := Nat.le_of_mul_le_mul_left (Nat.le_of_add_right_le h)
        (Nat.zero_lt_succ 1)
      ⟨fun _ hr => Nat.le_trans (Nat.mul_le_mul_left _ hr)
          (Nat.le_trans (Nat.le_of_eq (Nat.mul_one i)) hi),
        fun _ hr => Nat.le_trans (Nat.add_le_add
          (Nat.le_trans (Nat.mul_le_mul_left _ hr) (Nat.le_of_eq (Nat.mul_comm i 2)))
          (Nat.le_refl j)) h⟩⟩

/-- Equivalently all dominant dual monomials are integral. -/
theorem allDual (d i j : Nat) : Inside d i j ↔
    ∀ k l m : Nat, l ≤ k → 2 * m ≤ k → i * l + j * m ≤ d * k :=
  ⟨fun h k l m hl hm =>
    let e := (integral_iff d i j).mpr h
    Generated.rec (motive := fun a b c _ => i * b + j * c ≤ d * a)
      (Nat.le_refl _)
      (fun {_a b c r} _ hr ih =>
        let eq : i * (b + r) + j * c = i * b + j * c + i * r :=
          (congrArg (· + j * c) (Nat.mul_add i b r)).trans (Nat.add_right_comm _ _ _)
        Nat.le_trans (Nat.le_of_eq eq) (Nat.add_le_add ih (e.1 r hr)))
      (fun {a b c r} _ hr ih =>
        let eq : i * (b + r) + j * (c + 1) = i * b + j * c + (i * r + j) :=
          (congrArg (· + (j * c + j)) (Nat.mul_add i b r)).trans
            (Nat.add_add_add_comm _ _ _ _)
        let rhs : d * (a + 2) = d * a + 2 * d :=
          (Nat.mul_add d a 2).trans (congrArg (d * a + ·) (Nat.mul_comm d 2))
        Nat.le_trans (Nat.le_of_eq eq) (Nat.le_trans (Nat.add_le_add ih (e.2 r hr))
          (Nat.le_of_eq rhs.symm)))
      ((dual k l m).mpr ⟨hl,hm⟩),
   fun h =>
    let hp := h 2 2 1 (Nat.le_refl _) (Nat.le_refl _)
    let lhs : 2 * i + j = i * 2 + j * 1 :=
      (congrArg (· + j) (Nat.mul_comm _ _)).trans (congrArg (i * 2 + ·) (Nat.mul_one j).symm)
    Nat.le_trans (Nat.le_of_eq lhs) (Nat.le_trans hp (Nat.le_of_eq (Nat.mul_comm d 2)))⟩

end BKN.Bounds

#print axioms BKN.Bounds.support
#print axioms BKN.Bounds.boundary
#print axioms BKN.Bounds.firstRay
#print axioms BKN.Bounds.secondRay
#print axioms BKN.Bounds.dual
#print axioms BKN.Bounds.integral_iff
#print axioms BKN.Bounds.allDual

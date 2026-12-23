import Mathlib.Data.Nat.GCD.Basic

/-!
The orbit in Radu's criterion for m = 882 and shift 341.
Here 24m = 21168 and the weighted exponent sum is 6.
The finite check reduces to the 168 residues of a unit.
-/
namespace MST87

def InOrbit (t : ℕ) : Prop :=
  t < 882 ∧ ∃ u : ℕ, Nat.Coprime u 21168 ∧ (4 * t + 1) % 3528 = (1365 * u ^ 2) % 3528

def Selected (t : ℕ) : Prop := t = 341 ∨ t = 593 ∨ t = 719

def RaduClass (t : ℕ) : Prop :=
  t < 882 ∧ ∃ u : ℕ, Nat.Coprime u 21168 ∧ t = (341 * u ^ 2 + (u ^ 2 - 1) / 24 * 6) % 882

/-- Squares of units modulo 24m have only three possible residues modulo 168. -/
theorem square_class {u : ℕ} (hu : Nat.Coprime u 21168) :
    u ^ 2 % 168 = 1 ∨ u ^ 2 % 168 = 25 ∨ u ^ 2 % 168 = 121 :=
  let hv : Nat.Coprime u 168 := hu.of_dvd_right (by decide)
  let hw : Nat.Coprime (u % 168) 168 :=
    Nat.coprime_iff_gcd_eq_one.mpr ((Nat.gcd_rec 168 u).symm.trans hv.symm)
  let test : ∀ x : Fin 168, Nat.Coprime x.val 168 →
      (x.val ^ 2 % 168 = 1 ∨ x.val ^ 2 % 168 = 25 ∨ x.val ^ 2 % 168 = 121) :=
    by decide +kernel
  (Nat.pow_mod u 2 168).symm ▸ test ⟨u % 168, Nat.mod_lt _ (by decide)⟩ hw

private lemma reduce_product (x : ℕ) :
    (1365 * x) % 3528 = (1365 * (x % 168)) % 3528 := by
  omega

private lemma small {t : ℕ} (ht : t < 882) : 4 * t + 1 < 3528 := by omega

private lemma read_class {t : ℕ} (h : 4 * t + 1 = 1365 ∨ 4 * t + 1 = 2373 ∨ 4 * t + 1 = 2877) :
    t = 341 ∨ t = 593 ∨ t = 719 := by omega

private theorem orbit_forward {t : ℕ} (hi : InOrbit t) : Selected t :=
  match hi with
  | ⟨ht, u, hu, he⟩ =>
    have value : ∀ x, u ^ 2 % 168 = x → 4 * t + 1 = 1365 * x % 3528 := fun _ eq =>
      (Nat.mod_eq_of_lt (small ht)).symm.trans
        (he.trans ((reduce_product _).trans (congrArg (fun r => 1365 * r % 3528) eq)))
    read_class ((square_class hu).imp (value 1) (Or.imp (value 25) (value 121)))

private lemma shift_congr {t x : ℕ} (ht : t < 882) (hx : x % 24 = 1) :
    t = (341 * x + (x - 1) / 24 * 6) % 882 ↔ (4 * t + 1) % 3528 = (1365 * x) % 3528 := by
  omega

private theorem square_mod_24 {u : ℕ} (hu : Nat.Coprime u 21168) : u ^ 2 % 24 = 1 :=
  have h := square_class hu
  by omega

/-- The shift in Radu's residue formula is absorbed by the map t ↦ 4t + 1. -/
theorem orbit_criterion (t : ℕ) : RaduClass t ↔ InOrbit t :=
  and_congr_right fun ht => exists_congr fun _ =>
    and_congr_right fun hu => shift_congr ht (square_mod_24 hu)

/-- The three units 1, 5 and 11 witness the three classes. -/
theorem orbit (t : ℕ) : InOrbit t ↔ Selected t :=
  ⟨orbit_forward, fun h =>
    match h with
    | .inl e => e.symm ▸ (show InOrbit 341 from ⟨by decide, 1, by decide, by decide⟩)
    | .inr (.inl e) => e.symm ▸ (show InOrbit 593 from ⟨by decide, 5, by decide, by decide⟩)
    | .inr (.inr e) => e.symm ▸ (show InOrbit 719 from ⟨by decide, 11, by decide, by decide⟩)⟩

theorem orbit_min : InOrbit 341 ∧ ∀ t, InOrbit t → 341 ≤ t :=
  ⟨(orbit _).mpr (Or.inl rfl), fun t ht =>
    have h : t = 341 ∨ t = 593 ∨ t = 719 := (orbit _).mp ht
    by omega⟩

end MST87

module

public import MirrorPeriods.Gauss
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Removing one Euler factor

A sequence satisfying the prime-power congruences admits a first
Euler factor over the base ring, and the residual sequence satisfies
the same congruences. Values at index zero are unused throughout.
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Gauss

variable {R : Type*} [CommRing R] {p d : ℕ} {σ : R →+* R} {q : ℕ → R}

/-- Prime powers suffice to test divisibility by an integer. -/
def Glue (R : Type*) [CommRing R] : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ x : R,
    (∀ p k : ℕ, p.Prime → p^k ∣ d → (p:R)^k ∣ x) → (d:R) ∣ x

def Good (q : ℕ → R) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ σ : R →+* R, IsLift p σ ∧ Congruences p σ q

def Vanishes (q : ℕ → R) (d : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j < d → q j = 0

def atom (d : ℕ) (c : R) (m : ℕ) : R :=
  if d ∣ m then (d:R) * c ^ (m / d) else 0

theorem weighted_power (hp : p.Prime) (hs : IsLift p σ) (c : R) {n d e : ℕ}
    (h : p^n ∣ d * e) :
    (p:R)^(n+1) ∣ (d:R) * (c ^ (e*p) - σ (c ^ e)) := by
  induction n generalizing d with
  | zero => simpa only [pow_mul, zero_add, pow_one] using dvd_mul_of_dvd_right (hs (c^e)) (d:R)
  | succ n ih =>
    by_cases hd : p ∣ d
    · obtain ⟨d, rfl⟩ := hd
      rw [pow_succ' p, mul_assoc] at h
      simpa only [pow_succ' (p:R) (n+1), Nat.cast_mul, mul_assoc] using
        mul_dvd_mul (dvd_refl (p:R)) (ih (Nat.dvd_of_mul_dvd_mul_left hp.pos h))
    · obtain ⟨t, rfl⟩ :=
        ((hp.coprime_iff_not_dvd.mpr hd).pow_left (n+1)).dvd_of_dvd_mul_left h
      simpa only [mul_comm (p^(n+1)) t, mul_right_comm t (p^(n+1)) p, pow_mul, map_pow] using
        dvd_mul_of_dvd_right (dvd_sub_pow_of_dvd_sub (hs (c^t)) (n+1)) (d:R)

theorem atom_good (hp : p.Prime) (hs : IsLift p σ) (hd : 0 < d) (c : R) :
    Congruences p σ (atom d c) := by
  intro h _ n
  by_cases he : d ∣ h * p^n
  · obtain ⟨e,he⟩ := he
    have hdiv : p ^ n ∣ d * e := he ▸ dvd_mul_left _ h
    rw [pow_succ p, ← mul_assoc, he, mul_assoc]
    simpa [atom, Nat.mul_div_cancel_left _ hd, ← mul_sub] using weighted_power hp hs c hdiv
  · by_cases hm : d ∣ h * p^(n+1)
    · simp only [atom, ite_eq_left hm, ite_eq_right he, map_zero, sub_zero]
      obtain ⟨k,hk⟩ := hm
      have hc : ¬p ∣ k := by
        rintro ⟨j, rfl⟩
        exact he ⟨j, Nat.mul_right_cancel hp.pos
          (by simpa only [pow_succ, mul_assoc, mul_comm p j] using hk)⟩
      have hu := ((hp.coprime_iff_not_dvd.mpr hc).pow_left (n+1)).dvd_of_dvd_mul_right
        (show p^(n+1) ∣ d*k from hk ▸ dvd_mul_left _ h)
      exact dvd_mul_of_dvd_left (by simpa using map_dvd (Nat.castRingHom R) hu) _
    · simp [atom, hm, he]

theorem Good.first_dvd (hq : Good q) (hg : Glue R) (hd : 0 < d) (h : Vanishes q d) :
    (d:R) ∣ q d := by
  refine hg hd _ fun p k hp hk => ?_
  cases k with
  | zero => simp
  | succ n =>
    obtain ⟨m, hm⟩ := hk
    rw [mul_comm] at hm
    have hpos := Nat.pos_of_mul_pos_right (hm ▸ hd : 0 < m * p^(n+1))
    have hlt : m * p^n < d := by
      simpa only [hm] using Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)) hpos
    obtain ⟨σ, _, hc⟩ := hq p hp
    simpa only [hm, h _ (Nat.mul_pos hpos (pow_pos hp.pos n)) hlt, map_zero, sub_zero] using hc m hpos n

theorem Good.remove (hq : Good q) (hg : Glue R) (hd : 0 < d) (h : Vanishes q d) :
    ∃ c : R, Good (q - atom d c) ∧ Vanishes (q - atom d c) (d+1) := by
  obtain ⟨c, he⟩ := hq.first_dvd hg hd h
  refine ⟨c, fun p hp => ?_, ?_⟩
  · obtain ⟨σ, hs, hc⟩ := hq p hp
    refine ⟨σ, hs, fun m hm n => ?_⟩
    simpa only [Pi.sub_apply, map_sub, sub_sub_sub_comm (q _) (σ _) (atom d c _) (σ _)] using
      dvd_sub (hc m hm n) (atom_good hp hs hd c m hm n)
  · intro j hj hjd
    rcases (Nat.le_of_lt_succ hjd).eq_or_lt with rfl | hjd
    · simp [atom, he, Nat.div_self hj]
    · simp [atom, h j hj hjd, Nat.not_dvd_of_pos_of_lt hj hjd]

theorem Good.scale (hq : Good q) (a : ℤ) : Good (fun n => (a:R) * q n) := by
  intro p hp
  obtain ⟨σ, hs, hc⟩ := hq p hp
  refine ⟨σ, hs, fun h hh n => ?_⟩
  simpa only [map_mul, map_intCast, mul_sub] using dvd_mul_of_dvd_right (hc h hh n) (a:R)

end MirrorPeriods.Gauss

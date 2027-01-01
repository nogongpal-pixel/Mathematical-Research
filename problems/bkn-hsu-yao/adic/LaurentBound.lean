/-
Model ID: GPT-6 (exact ID unavailable)
Eliminate negative Laurent degrees by a common shift, then compare coefficients.
-/
import Unique

open Filter Topology

namespace BKN.Five

private def shiftCoeff (c : ℕ → ℂ) (k n : ℕ) : ℂ :=
  if n < k then 0 else c (n-k)

private theorem shiftSum (c : ℕ → ℂ) (k : ℕ) {u a : ℂ}
    (h : HasSum (fun n => c n * u^n) a) :
    HasSum (fun n => shiftCoeff c k n * u^n) (a * u^k) :=
  let f := fun n => shiftCoeff c k n * u^n
  have hzero : ∑ i ∈ Finset.range k, f i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [f, shiftCoeff, Finset.mem_range.mp hi]
  have htail : HasSum (fun n => f (n+k)) (a * u^k) :=
    (h.mul_right (u^k)).congr_fun fun n => by
      simp [f, shiftCoeff, pow_add, mul_assoc]
  (show a * u^k + ∑ i ∈ Finset.range k, f i = a * u^k by rw [hzero,add_zero]) ▸
    ((hasSum_nat_add_iff (f := f) k).mp htail)

private def monoCoeff (a : ℂ) (j : ℤ) (k n : ℕ) : ℂ :=
  if n = (j+(k:ℤ)).toNat then a else 0

private theorem monoSum (a u : ℂ) (j : ℤ) (k : ℕ) (hu : u ≠ 0)
    (hj : 0 ≤ j + (k:ℤ)) :
    HasSum (fun n => monoCoeff a j k n * u^n) (a * u^j * u^k) :=
  have he : a * u^((j+(k:ℤ)).toNat) = a * u^j * u^k := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hj, zpow_add₀ hu, zpow_natCast, mul_assoc]
  have hs := hasSum_ite_eq (j+(k:ℤ)).toNat (a * u^((j+(k:ℤ)).toNat))
  have ht : HasSum (fun n => monoCoeff a j k n * u^n) (a * u^((j+(k:ℤ)).toNat)) :=
    hs.congr_fun fun n => by
      by_cases hn : n = (j+(k:ℤ)).toNat
      all_goals simp [monoCoeff, hn]
  he ▸ ht

private theorem finiteShiftSum (s : Finset (ℤ × ℤ × ℤ)) (p : ℤ × ℤ × ℤ → ℂ)
    (u v w : ℂ) (k : ℕ) (hu : u ≠ 0) (hk : ∀ i ∈ s, 0 ≤ i.1 + (k:ℤ)) :
    HasSum (fun n => (∑ i ∈ s, monoCoeff (p i * v^i.2.1 * w^i.2.2) i.1 k n) * u^n)
      ((∑ i ∈ s, p i * u^i.1 * v^i.2.1 * w^i.2.2) * u^k) :=
  let g := fun (i : ℤ × ℤ × ℤ) n => monoCoeff (p i * v^i.2.1 * w^i.2.2) i.1 k n * u^n
  let a := fun (i : ℤ × ℤ × ℤ) => p i * v^i.2.1 * w^i.2.2 * u^i.1 * u^k
  have hs := hasSum_sum (f := g) (a := a) (s := s) fun i hi =>
    monoSum _ _ _ _ hu (hk i hi)
  have he : (∑ i ∈ s, a i) = (∑ i ∈ s, p i * u^i.1 * v^i.2.1 * w^i.2.2) * u^k := by
    rw [Finset.sum_mul]
    simp only [a, mul_assoc, mul_left_comm, mul_comm]
  (he ▸ hs : HasSum (fun n => ∑ i ∈ s, g i n)
    ((∑ i ∈ s, p i * u^i.1 * v^i.2.1 * w^i.2.2) * u^k)).congr_fun fun n =>
      Finset.sum_mul _ _ _


theorem laurentBound
    (c : ℕ → ℂ) (s : Finset (ℤ × ℤ × ℤ)) (p : ℤ × ℤ × ℤ → ℂ)
    (v w : ℂ) (h : ∀ᶠ u : ℂ in 𝓝[≠] 0, HasSum (fun n => c n * u^n)
      (∑ i ∈ s, p i * u^i.1 * v^i.2.1 * w^i.2.2)) :
    ∀ d : ℕ, (∀ i ∈ s, i.1 < (d:ℤ)) → c d = 0 :=
  let k := s.sup (fun i => (-i.1).toNat)
  let b := fun n => ∑ i ∈ s, monoCoeff (p i * v^i.2.1 * w^i.2.2) i.1 k n
  have hk : ∀ i ∈ s, 0 ≤ i.1 + (k:ℤ) := fun i hi =>
    have hi' : (-i.1).toNat ≤ k := Finset.le_sup (f := fun i => (-i.1).toNat) hi
    by omega
  have hn : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 := eventually_mem_nhdsWithin
  have hh : ∀ᶠ u : ℂ in 𝓝[≠] 0,
      HasSum (fun n => (shiftCoeff c k n - b n) * u^n) 0 :=
    (h.and hn).mono fun u hu =>
      have hs := (shiftSum c k hu.1).sub (finiteShiftSum s p u v w k hu.2 hk)
      have ht : HasSum (fun n => shiftCoeff c k n * u^n - b n * u^n) 0 := by
        simpa only [sub_self] using hs
      ht.congr_fun fun _ => sub_mul _ _ _
  fun d hd =>
    have hb : b (d+k) = 0 := Finset.sum_eq_zero fun i hi =>
      have h₁ := hd i hi
      have h₂ := hk i hi
      if_neg (show d + k ≠ (i.1+(k:ℤ)).toNat by omega)
    have hz := uniqueZero (fun n => shiftCoeff c k n - b n) hh (d+k)
    by simpa [shiftCoeff, hb] using hz

end BKN.Five


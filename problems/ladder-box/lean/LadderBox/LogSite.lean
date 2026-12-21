
import LadderBox.PhysicalSector
import LadderBox.GapExposure

/-! # Matching logarithmic denominators at a single site -/

noncomputable section
namespace LadderBox.OrderedGaps
open Finset Real

variable {n k p : ℕ} {t : Option (Fin n) → ℝ} {g : Gap n → ℝ} {x q : ℝ}

theorem headMultiplicity (hk : k ≤ n) (c : ℝ) :
    (∑ i : Fin n, if i.val < k then c else 0) = k * c :=
  have h := sum_range_add (fun i => if i < k then c else 0) k (n-k)
  have h₁ : (∑ i ∈ range k, if i < k then c else 0) = ∑ _i ∈ range k, c :=
    sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have h₂ : (∑ i ∈ range (n-k), if k+i < k then c else 0) = 0 :=
    sum_eq_zero fun i _ => if_neg (not_lt_of_ge (Nat.le_add_right k i))
  (Fin.sum_univ_eq_sum_range (fun i => if i < k then c else 0) n).trans (by
    simpa only [Nat.add_sub_of_le hk, h₁, h₂, add_zero, sum_const, card_range,
      nsmul_eq_mul] using h)

private theorem max_double (a : ℝ) : 2 * max a 0 = a + |a| :=
  (le_total 0 a).elim
    (fun h => by rw [max_eq_left h, abs_of_nonneg h, two_mul])
    (fun h => by rw [max_eq_right h, abs_of_nonpos h, add_neg_cancel, mul_zero])

theorem exponent_cancellation {H W : ℝ} (hH : 0 < H) (hW : 0 < W)
    (hq : 0 < q) (a b : ℝ) :
    (a + b) - log (H^2) * q =
      -(|a| + |b|) - 2 * q * log W -
        2 * q * log (H / (W * exp ((max a 0 + max b 0) / q))) :=
  have hf := mul_div_cancel₀ (max a 0 + max b 0) hq.ne'
  calc
    _ = a + b - 2 * log H * q := by rw [log_pow, Nat.cast_ofNat]
    _ = _ := by
      rw [log_div hH.ne' (mul_pos hW (exp_pos _)).ne', log_mul hW.ne' (exp_pos _).ne',
        log_exp]
      linarith only [hf, max_double a, max_double b]

theorem siteShift (hx : 0 < x) (ht : ∀ i, 0 < t i) (q : ℝ) (k : ℕ) (i : Fin n) :
    log (t (some i)) * q -
      2 * q * log (if i.val < k then t none / x else t (some i)) =
    sectorShift n k (some i) * q * log (t (some i)) +
      (if i.val < k then 2 * q * (log x - log (t none)) else 0) :=
  if hi : i.val < k then by
    simp only [sectorShift, if_pos hi, log_div (ht none).ne' hx.ne']
    ring
  else by
    simp only [sectorShift, if_neg hi]
    ring

theorem Sector.H_pos (r : Sector n) (a b : Fin n → ℝ) (q : ℝ) (i : Fin n) :
    0 < r.H a b q i :=
  add_pos_of_pos_of_nonneg r.hτ (sum_nonneg fun _ _ =>
    mul_nonneg (r.ht _).le (add_nonneg (add_nonneg (exp_pos _).le (exp_pos _).le)
      (mul_nonneg (exp_pos _).le (exp_pos _).le)))


theorem mainWeight_eq (r : Sector n) (i : Fin n) :
    r.weight (mainTerm r.k r.p i) = if i.val < r.k then r.τ else r.t i :=
  if hi : i.val < r.k then by simp [mainTerm, hi, Sector.weight]
  else if hp : i.val < r.p then by simp [mainTerm, hi, hp, Sector.weight]
  else by simp [mainTerm, hi, hp, Sector.weight]

/-- The corner ratio recovers the denominator of the logarithm, with
its largest exponential and leading coefficient taken out. -/
theorem siteRatio (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (hg : ∀ a, 0 ≤ g a) (q : ℝ) (i : Fin n) :
    let a := position g false k
    let b := position g true p
    let r := Sector.ofGamma hkp hpn hx ht
    faceRatio k p x (t, gapValue g q) i univ =
      r.H a b q i / ((if i.val < k then t none / x else t (some i)) *
        exp ((max (a i) 0 + max (b i) 0)/q)) :=
  let r := Sector.ofGamma hkp hpn hx ht
  (faceRatio_eq hkp hpn hx (w := (t, gapValue g q)) ht i univ).trans
    ((r.ratio_eq i hg q).symm.trans (by
      rw [r.D_eq i hg, mainWeight_eq]
      rfl))

def rowExponent (T a b H q : ℝ) := log T * q + (a + b) - log (H^2) * q

theorem siteExponent (hkp : k ≤ p) (hpn : p ≤ n) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (hg : ∀ a, 0 ≤ g a) (hq : 0 < q) (i : Fin n) :
    let a := position g false k
    let b := position g true p
    let r := Sector.ofGamma hkp hpn hx ht
    rowExponent (t (some i)) (a i) (b i) (r.H a b q i) q =
      sectorShift n k (some i) * q * log (t (some i)) +
      (if i.val < k then 2 * q * (log x - log (t none)) else 0) -
      (|a i| + |b i|) - 2 * q * log (faceRatio k p x (t, gapValue g q) i univ) :=
  let a := position g false k
  let b := position g true p
  let r := Sector.ofGamma hkp hpn hx ht
  have hw : 0 < (if i.val < k then t none / x else t (some i)) :=
    iteInduction (fun _ => div_pos (ht none) hx) (fun _ => ht _)
  have hh := exponent_cancellation (r.H_pos a b q i) hw hq (a i) (b i)
  have hr := siteRatio hkp hpn hx ht hg q i
  by
    simp only [rowExponent, hr]
    linarith only [hh, siteShift hx ht q k i]

end LadderBox.OrderedGaps
end


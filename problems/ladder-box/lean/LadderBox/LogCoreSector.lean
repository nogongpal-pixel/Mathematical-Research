import LadderBox.LogSite
import LadderBox.LogWeights
import LadderBox.LogIntegral
import LadderBox.GapNormalization

/-!
# Exact integrand equality in the logarithmic sign sectors

The loop number is m+1. The first list has k negative sites and the second
has p, with k ≤ p. Recovering the positions from nonnegative spacings
gives the full-corner integrand times the product of gap variables.
No rate normalization or power of q is included in this equality.
-/

noncomputable section
namespace LadderBox.OrderedGaps
open Real Finset

variable {m k p : ℕ} {x q : ℝ} {t : Option (Fin (m+1)) → ℝ} {g : Gap (m+1) → ℝ}

def sectorLogPoint (k p : ℕ) (t : Option (Fin (m+1)) → ℝ)
    (g : Gap (m+1) → ℝ) : Ordered.P m :=
  (position g false k, position g true p, fun i => t (some i), t none)

theorem logH_eq_sectorH (hkp : k ≤ p) (hpn : p ≤ m+1) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (q : ℝ) (g : Gap (m+1) → ℝ) (i : Fin (m+1)) :
    Ordered.logH x q (sectorLogPoint k p t g) i =
      (Sector.ofGamma hkp hpn hx ht).H (position g false k) (position g true p) q i :=
  have he : (univ.filter fun j : Fin (m+1) => j ≤ i) = Iic i :=
    Finset.ext fun j => by simp
  by simp only [Ordered.logH, Ordered.H, Ordered.fromLogs, Ordered.expList,
    sectorLogPoint, he, Sector.ofGamma, Sector.H]

theorem site_exp_eq (a b q : ℝ) {T H : ℝ} (hT : 0 < T) (hH : 0 < H) :
    T ^ q * exp (a + b) / ((H^2)^q) = exp (rowExponent T a b H q) := by
  rw [rowExponent, exp_sub, exp_add (log T * q), rpow_def_of_pos hT,
    rpow_def_of_pos (pow_pos hH 2)]

theorem logCore_exp (hkp : k ≤ p) (hpn : p ≤ m+1) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (q : ℝ) (g : Gap (m+1) → ℝ) :
    let a := position g false k
    let b := position g true p
    let r := Sector.ofGamma hkp hpn hx ht
    Ordered.logCore x q (sectorLogPoint k p t g) =
      exp (-t none - (∑ i, t (some i)) +
        ∑ i, rowExponent (t (some i)) (a i) (b i) (r.H a b q i) q) :=
  let a := position g false k
  let b := position g true p
  let r := Sector.ofGamma hkp hpn hx ht
  calc
    _ = exp (-t none - ∑ i, t (some i)) *
        ∏ i, exp (rowExponent (t (some i)) (a i) (b i) (r.H a b q i) q) :=
      congrArg (exp (-t none - ∑ i, t (some i)) * ·)
        (prod_congr rfl fun i _ =>
          (congrArg (fun H => t (some i) ^ q * exp (a i + b i) / ((H^2)^q))
            (logH_eq_sectorH hkp hpn hx ht q g i)).trans
              (site_exp_eq (a i) (b i) q (ht _) (r.H_pos a b q i)))
    _ = _ := by
      simp only [← exp_sum, ← exp_add]
      rfl

theorem rows_sum (hkp : k ≤ p) (hpn : p ≤ m+1) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (hg : ∀ i, 0 ≤ g i) (hq : 0 < q) :
    let a := position g false k
    let b := position g true p
    let r := Sector.ofGamma hkp hpn hx ht
    (∑ i, rowExponent (t (some i)) (a i) (b i) (r.H a b q i) q) =
      (∑ i, sectorShift (m+1) k (some i) * q * log (t (some i))) +
      k * (2 * q * (log x - log (t none))) - (∑ a, gapRate (m+1) k p a * g a)
      - 2 * q * laplaceSum k p x (t, gapValue g q) :=
  let a := position g false k
  let b := position g true p
  calc
    _ = ∑ i : Fin (m+1),
        (sectorShift (m+1) k (some i) * q * log (t (some i)) +
        (if i.val < k then 2 * q * (log x - log (t none)) else 0) -
        (|a i| + |b i|) - 2 * q * log (faceRatio k p x (t, gapValue g q) i univ)) :=
      sum_congr rfl fun i _ => siteExponent hkp hpn hx ht hg hq i
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, headMultiplicity (hkp.trans hpn),
        sum_abs_gapRate k p hg, ← mul_sum]
      rfl

theorem gammaExponent_option (n k : ℕ) (t : Option (Fin n) → ℝ) (q : ℝ) :
    gammaExponent (sectorShift n k) t q =
      (-t none + -2 * (k : ℝ) * q * log (t none)) +
       (-(∑ i, t (some i)) + ∑ i, sectorShift n k (some i) * q * log (t (some i))) := by
  rw [gammaExponent, Fintype.sum_option, sum_add_distrib, sum_neg_distrib]
  rfl

theorem sectorExponent_eq (hkp : k ≤ p) (hpn : p ≤ m+1) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (hg : ∀ i, 0 ≤ g i) (hq : 0 < q) :
    let a := position g false k
    let b := position g true p
    let r := Sector.ofGamma hkp hpn hx ht;
    -((m : ℝ) + 1) * eulerMascheroniConstant * q + log x * (-((m : ℝ) + 1) * q) +
      (-t none - (∑ i, t (some i)) +
        ∑ i, rowExponent (t (some i)) (a i) (b i) (r.H a b q i) q) =
      sectorExponent k p x q t g :=
  by
    simp only [sectorExponent, tiltExponent, gammaExponent_option, Nat.cast_add,
      Nat.cast_one, rows_sum hkp hpn hx ht hg hq]
    ring

/-- Pointwise match, before the gap Jacobian or rate normalizations. -/
theorem logCore_sector (hkp : k ≤ p) (hpn : p ≤ m+1) (hx : 0 < x)
    (ht : ∀ i, 0 < t i) (hg : ∀ i, 0 ≤ g i) (hq : 0 < q) :
    ((exp (-((m : ℝ) + 1) * eulerMascheroniConstant * q) *
      x ^ (-((m : ℝ) + 1) * q) *
      Ordered.logCore x q (sectorLogPoint k p t g) : ℝ) : ℂ) =
    tilt (m+1) k x q *
      (activeWeight univ (sectorShift (m+1) k) (gapRate (m+1) k p) q
        (t, gapValue g q) *
       laplaceCorner k p x q (t, gapValue g q) univ) *
      ((∏ a, gapValue g q a : ℝ) : ℂ) :=
  calc
    _ = (exp (sectorExponent k p x q t g) : ℂ) := by
      rw [logCore_exp hkp hpn hx ht q g, rpow_def_of_pos hx,
        ← exp_add, ← exp_add, sectorExponent_eq hkp hpn hx ht hg hq]
    _ = _ := (weighted_sector_exp k p x hq t g).symm

end LadderBox.OrderedGaps
end

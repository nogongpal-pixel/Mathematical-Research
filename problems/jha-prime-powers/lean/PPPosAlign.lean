import PPCanonical
import PPFacts
import PPBlockUnit

noncomputable section
namespace Four.Tower.PrimePower
open Centered Orders Finset
variable {p : ℕ} [hp : Fact p.Prime]

private def pr (j : Kind) (m s : ℕ) := entry j m (m+s) / entry j m m

private lemma a_ne (s : ℕ) : a s ≠ 0 := by
  rw [a_eq,bin]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (pow_ne_zero _ (by norm_num))

private theorem pos_at (j : Kind) (m s : ℕ) (hs : 0<s) (hle : s ≤ m) :
    pr j m s = alpha j*height m/(s:ℚ) * a s^2 * shortFactors j m 0 (s-1) := by
  cases s with
  | zero => omega
  | succ t => simpa [pr,Nat.cast_succ] using positive_factor j m t hle

private theorem height_ratio (h5 : 5<p) (r : ℕ) :
    height (half p (r+2)) = (p:ℚ)*height (half p (r+1)) := by
  have H (l : ℕ) : 2*((half p l : ℕ):ℚ)+1 = (p:ℚ)^l := by exact_mod_cast canonical_length h5 l
  have h := H (r+2)
  rw [pow_succ, ← H (r+1)] at h
  unfold height
  linarith

private def correction (p k : ℕ) (z : ℚ) :=
  ((((4:ℚ)^(p-1))^k * a (p*k) / a k)^2) * z

private theorem correction_red (h5 : 5 < p) (k : ℕ) {z : ℚ} (hz : Reduced p z 1) :
    ∃ e : R p, Reduced p (correction p k z) (1+(p:R p)^3*e) := by
  obtain ⟨d,hd⟩ := Four.PrimeBlocks.normalized_unit h5 k
  refine ⟨2*d+(p:R p)^3*d^2,?_⟩
  have hh := reduced_mul (reduced_mul hd hd) hz
  convert hh using 1
  · unfold correction
    ring
  · ring

private theorem c_reduces (k : ℕ) :
    Reduced p (((4:ℚ)^(p-1))^(2*k)) ((c p)^(2*k)) := by
  refine ⟨((4:ℤ)^(p-1))^(2*k),1,hp.out.not_dvd_one,?_,?_⟩
  · push_cast; ring
  · unfold c; push_cast; ring


/-- Positive alignment follows from the scale relation of the explicit finite products. -/
theorem pos_align_of_short_scale (j : Kind) (h5 : 5 < p) (r k : ℕ)
    (hk : 0 < k) (hle : k ≤ half p (r+1))
    (hscale : ∃ z : ℚ, Reduced p z 1 ∧
      shortFactors j (half p (r+2)) 0 (p*k-1) = shortFactors j (half p (r+1)) 0 (k-1)*z) :
    ∃ e : R p, (canonicalRow p j).pos (r+2) (p*k) * c p^(2*k) =
      (canonicalRow p j).pos (r+1) k * (1+(p:R p)^3*e) := by
  let m := half p (r+1)
  let m' := half p (r+2)
  have hsplit := split_half hp.out h5 (r+1)
  have hle' : p*k ≤ m' := by dsimp [m']; rw [hsplit]; exact (Nat.mul_le_mul_left _ hle).trans (by omega)
  have hpk := Nat.mul_pos hp.out.pos hk
  obtain ⟨z,hz,he⟩ := hscale
  obtain ⟨e,ht⟩ := correction_red h5 k hz
  have ho {s l : ℕ} (hs : 0<s) (hle : s ≤ half p l) :
      Reduced p (pr j (half p l) s) (rationalResidue p (pr j (half p l) s)) := by
    apply reduce_nonneg
    exact le_trans (by decide : (0:ℤ) ≤ 1)
      (entry_off_order j h5 (canonical_length h5 l) (by omega) (by omega : half p l+s ≠ half p l))
  have hQ : pr j m' (p*k) * ((4:ℚ)^(p-1))^(2*k) = pr j m k * correction p k z := by
    have hij := height_ratio h5 r
    change height m' = (p:ℚ)*height m at hij
    change shortFactors j m' 0 (p*k-1) = shortFactors j m 0 (k-1)*z at he
    rw [pos_at j m' _ hpk hle', pos_at j m _ hk hle, hij, he, Nat.cast_mul]
    unfold correction
    rw [Nat.mul_comm 2 k, pow_mul]
    have hkq : (k:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    field_simp [a_ne]
  refine ⟨e, Reduced.unique hp.out (reduced_mul (ho hpk hle') (c_reduces k)) ?_⟩
  rw [hQ]
  exact reduced_mul (ho hk hle) ht

end Four.Tower.PrimePower

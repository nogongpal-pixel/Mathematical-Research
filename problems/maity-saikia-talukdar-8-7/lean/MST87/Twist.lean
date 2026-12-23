import MST87.Gauss
import MST87.Parity

namespace MST87
noncomputable section
open PowerSeries KS.Jacobi
open scoped Classical

theorem stretch_inj (d : ℕ) (hd : 0 < d) : Function.Injective (stretch d hd) := by
  intro a b h
  ext n
  simpa [coeff_stretch, Nat.mul_div_cancel_left _ hd] using congrArg (coeff (d*n)) h

private theorem stretch_supp (d : ℕ) (hd : 0 < d) (s : ℕ)
    (g : ℕ → ℕ) (v : ℕ → ℤ) :
    stretch d hd (mk fun n => if ∃ m, n = s * g m then v (n/s) else 0) =
      mk fun n => if ∃ m, n = d*s * g m then v (n/(d*s)) else 0 := by
  ext n
  by_cases h : d ∣ n
  · rcases h with ⟨k, rfl⟩
    simp [coeff_stretch, Nat.mul_div_cancel_left _ hd, Nat.mul_div_mul_left _ _ hd,
      Nat.mul_assoc, hd.ne']
  · rw [coeff_stretch, if_neg h, coeff_mk, if_neg (show ¬ ∃ m, n = d*s*g m from
      fun ⟨m,hm⟩ => h ⟨s*g m, hm.trans (Nat.mul_assoc d s (g m))⟩)]

theorem stretch_psi (d : ℕ) (hd : 0 < d) (s : ℕ) (_hs : 0 < s) :
    stretch d hd (psi s) = psi (d*s) :=
  stretch_supp d hd s (fun m => m*(m+1)/2) (fun _ => 1)

theorem stretch_theta (d : ℕ) (hd : 0 < d) (s : ℕ) (_hs : 0 < s) :
    stretch d hd (theta s) = theta (d*s) := by
  rw [theta, theta, map_add, map_one, map_mul, map_ofNat,
    stretch_supp d hd s (fun m => (m+1)^2) (fun n => (-1:ℤ)^n)]

theorem stretch_phi (d : ℕ) (hd : 0 < d) (s : ℕ) (_hs : 0 < s) :
    stretch d hd (phi s) = phi (d*s) := by
  rw [phi, phi, map_add, map_one, map_mul, map_ofNat,
    stretch_supp d hd s (fun m => (m+1)^2) (fun _ => 1)]

theorem negq_stretch_two (x : PS) :
    negq (stretch 2 (by decide) x) = stretch 2 (by decide) x := by
  ext n
  by_cases h : 2 ∣ n
  · simp [negq, coeff_rescale, (even_iff_two_dvd.mpr h).neg_one_pow]
  · simp [negq, coeff_rescale, coeff_stretch,h]

theorem negq_F_two (s : ℕ) (hs : 0 < s) : negq (F (2*s)) = F (2*s) := by
  rw [← stretch_F 2 (by decide) s hs, negq_stretch_two]

private theorem agree_F {n N d : ℕ} (hd : 0 < d) (h : n ≤ N) :
    Agree n (f N d) (F d) := fun _ hm => (F_stable hd (hm.trans h)).symm

private theorem agree_neg {n : ℕ} {a b : PS} (hab : Agree n a b) :
    Agree n (negq a) (negq b) := fun j hj => by
  simpa only [negq, KS.cf, coeff_rescale] using congrArg ((-1:ℤ)^j * ·) (hab j hj)

theorem F_twist : F 1 * negq (F 1) * F 4 = F 2 ^ 3 := by
  ext n
  have h1 := agree_F (d:=1) (by decide) (n:=n) (N:=2*n) (by omega)
  exact (((h1.mul (agree_neg h1)).mul (agree_F (by decide) (le_refl n))) n (le_refl n)).symm.trans
    ((congrArg (coeff n) (ff_twist n)).trans
      (((agree_F (by decide) (n:=n) (by omega)).mul
        ((agree_F (by decide) (le_refl n)).pow 2) n (le_refl n)).trans
        (congrArg (coeff n) (pow_succ' (F 2) 2).symm)))

theorem F_nonzero (d : ℕ) : F d ≠ 0 :=
  fun h => one_ne_zero (α:=ℤ) ((cc_F d).symm.trans ((congrArg constantCoeff h).trans
    (map_zero constantCoeff)))

theorem phi_gauss : phi 1 * F 2 = negq (F 1)^2 := by
  simpa only [map_mul, map_pow, theta_twist, show negq (F 2) = F 2 from negq_F_two 1 (by decide)]
    using congrArg negq (gauss 1 (by decide))

theorem theta_mul_phi_one : theta 1 * phi 1 = theta 2 ^ 2 := by
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (F_nonzero 2)) (pow_ne_zero 2 (F_nonzero 4)))
  calc
    _ = (theta 1*F 2) * (phi 1*F 2) * F 4^2 := by ring
    _ = (F 2^3)^2 := by rw [show theta 1 * F 2 = _ from gauss 1 (by decide), phi_gauss,
      ← mul_pow, ← mul_pow, F_twist]
    _ = (theta 2*F 4)^2 * F 2^2 := by rw [show theta 2 * F 4 = _ from gauss 2 (by decide)] ; ring
    _ = _ := by ring

theorem theta_mul_phi (d : ℕ) (hd : 0 < d) : theta d * phi d = theta (2*d)^2 := by
  simpa only [map_mul, map_pow, stretch_theta d hd 1 (by decide), stretch_phi d hd 1 (by decide),
    stretch_theta d hd 2 (by decide), Nat.mul_one, Nat.mul_comm d 2] using
      congrArg (stretch d hd) theta_mul_phi_one
end
end MST87

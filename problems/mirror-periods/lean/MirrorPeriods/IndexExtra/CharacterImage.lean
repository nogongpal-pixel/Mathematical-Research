module

public import MirrorPeriods.IndexExtra.Cyclic

/-!
# Exact order and kernel of the projective determinant character
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

noncomputable def restrictedChi (n : ℕ) : restricted n →* ℂˣ :=
  (chi n).comp (restricted n).subtype

theorem restricted_det_order (hn : 2 ≤ n) (k : ℤ) :
    chi n (restrictedGen n) ^ k = 1 ↔ index n ∣ k := by
  rw [chi_restricted,← zpow_mul,zeta_zpow_iff (defect_bound n hn).1.ne',mul_comm]
  exact gcd_cancel (defect_bound n hn).1 _ _

theorem restricted_character (hn : 2 ≤ n) (k : ℤ) :
    (∀ g : restricted n, restrictedChi n g ^ k = 1) ↔ index n ∣ k := by
  constructor
  · intro h
    exact (restricted_det_order hn k).mp (h ⟨_,Subgroup.mem_zpowers _⟩)
  rintro hk ⟨g,hg⟩
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  change chi n (restrictedGen n ^ a) ^ k = 1
  rw [map_zpow, ← zpow_mul, zpow_mul', (restricted_det_order hn _).mpr hk, one_zpow]

theorem restricted_image (hn : 2 ≤ n) :
    (Nat.card (restrictedChi n).range : ℤ) = index n := by
  rw [restrictedChi,MonoidHom.range_comp,Subgroup.range_subtype,restricted,
    MonoidHom.map_zpowers,Nat.card_zpowers]
  exact exact_order (index_pos hn).le (restricted_det_order hn)

theorem image_card_formula {G H : Type} [Group G] [Group H] (f : G →* H) :
    (Nat.card f.range:ℤ) * (Nat.card f.ker:ℤ) = (Nat.card G:ℤ) := by
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,
    ← Subgroup.index_eq_card,← Nat.cast_mul,mul_comm f.ker.index,Subgroup.card_mul_index]

/-- The true character kernel has exactly h elements, without a coprimality hypothesis. -/
theorem restricted_kernel (hn : 2 ≤ n) :
    Nat.card (restrictedChi n).ker = defect n := by
  have h := image_card_formula (restrictedChi n)
  rw [restricted_image hn,restricted_size hn,← index_mul] at h
  exact_mod_cast mul_left_cancel₀ (index_pos hn).ne' h

theorem projectLoop_det_order (hn : 2 ≤ n) (k : ℤ) :
    chi n (projectLoop n) ^ k = 1 ↔ multiplier n * index n ∣ k := by
  rw [chi_loop,phaseUnit_zpow,phaseUnit_one]
  have hd : ((multiplier n*mPrime n:ℤ):ℚ) ≠ 0 := by
    exact_mod_cast (mul_pos (multiplier_pos n) (defect_bound n hn).1).ne'
  rw [root,← Int.cast_mul,clear_fraction _ _ _ hd]
  exact character_order hn k

/-- The common denominator of the mirror charges is the exact annihilator
of the determinant on the projective diagonal group. -/
theorem full_character (hn : 2 ≤ n) (k : ℤ) :
    (∀ g : Toric n, chi n g ^ k = 1) ↔ Clears k (mirrorCharges n) := by
  rw [mirror_order hn]
  constructor
  · exact fun h => (projectLoop_det_order hn _).mp (h _)
  intro hk g
  obtain ⟨a,b,rfl⟩ := projective_generators hn g
  have hu := (restricted_det_order hn _).mpr (dvd_of_mul_left_dvd hk)
  have hs := (zeta_zpow_iff (multiplier_pos n).ne' k).mpr (dvd_of_mul_right_dvd hk)
  rw [map_mul,map_zpow,map_zpow,mul_zpow,chi_sign]
  rw [← zpow_mul, zpow_mul', hu, one_zpow,one_mul,← zpow_mul,zpow_mul',hs,one_zpow]

theorem restricted_mirror (hn : 2 ≤ n) (k : ℤ) :
    (∀ g : restricted n, restrictedChi n g ^ k = 1) ↔
      Clears (multiplier n*k) (mirrorCharges n) :=
  (restricted_character hn k).trans (quotient_order hn k).symm

theorem kernel_restricted (hn : 2 ≤ n) : (chi n).ker ≤ restricted n := by
  intro g hg
  obtain ⟨a,b,rfl⟩ := projective_generators hn g
  rw [MonoidHom.mem_ker,map_mul,map_zpow,map_zpow,chi_sign] at hg
  have hu := congrArg (fun z : ℂˣ => z ^ mPrime n) hg
  change (_ * _) ^ mPrime n = (1:ℂˣ)^mPrime n at hu
  rw [mul_zpow,← zpow_mul,zpow_mul', ← map_zpow,restricted_annihilator hn,map_one,
    one_zpow,one_zpow,one_mul,← zpow_mul,zeta_zpow_iff (multiplier_pos n).ne'] at hu
  have hm := (m_multiplier n).mul_left b
  rw [mul_one] at hm
  rw [(sign_order n b).mpr (hm.dvd_iff.mp hu), mul_one (restrictedGen n ^ a)]
  exact Subgroup.mem_zpowers_iff.mpr ⟨a,rfl⟩

def kernelEquiv (hn : 2 ≤ n) : (restrictedChi n).ker ≃ (chi n).ker where
  toFun g := ⟨g.val.val,g.property⟩
  invFun g := ⟨⟨g.val,kernel_restricted hn g.property⟩,g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem full_kernel_size (hn : 2 ≤ n) : Nat.card (chi n).ker = defect n := by
  rw [← Nat.card_congr (kernelEquiv hn),restricted_kernel hn]

theorem full_image_size (hn : 2 ≤ n) :
    (Nat.card (chi n).range : ℤ) = multiplier n * index n := by
  have hd : 0 < defect n := Int.gcd_pos_of_ne_zero_left _ (defect_bound n hn).1.ne'
  apply mul_right_cancel₀ (Int.natCast_pos.mpr hd).ne'
  have h := image_card_formula (chi n)
  rw [full_kernel_size hn,toric_size hn,← index_mul,← mul_assoc] at h
  exact h

end MirrorPeriods.Index

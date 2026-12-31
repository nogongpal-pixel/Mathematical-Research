module

public import MirrorPeriods.IndexExtra.Projective

/-!
# Splitting and cardinality of the projective diagonal group
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n : ℕ}

noncomputable def signs (n : ℕ) := Subgroup.zpowers (projectSign n)

noncomputable def combineFactors (n : ℕ) : (restricted n × signs n) →* Toric n where
  toFun g := g.1.val * g.2.val
  map_one' := by
    exact mul_one (1:Toric n)
  map_mul' := by
    intro x y
    exact mul_mul_mul_comm x.1.val y.1.val x.2.val y.2.val

theorem combine_surjective (hn : 2 ≤ n) : Function.Surjective (combineFactors n) := by
  intro x
  obtain ⟨a,b,rfl⟩ := projective_generators hn x
  exact ⟨(⟨_,Subgroup.mem_zpowers_iff.mpr ⟨a,rfl⟩⟩,
    ⟨_,Subgroup.mem_zpowers_iff.mpr ⟨b,rfl⟩⟩),rfl⟩

theorem combine_injective (hn : 2 ≤ n) : Function.Injective (combineFactors n) := by
  apply (combineFactors n).ker_eq_bot_iff.mp
  apply le_bot_iff.mp
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ h
  change x*y = 1 at h
  obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨b,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  obtain ⟨ha,hb⟩ := (projective_kernel hn a b).mp h
  apply Subgroup.mem_bot.mpr
  exact Prod.ext (Subtype.ext ((restricted_order hn a).mpr ha))
    (Subtype.ext ((sign_order n b).mpr hb))

noncomputable def splitProjective (hn : 2 ≤ n) : (restricted n × signs n) ≃* Toric n :=
  MulEquiv.ofBijective (combineFactors n) ⟨combine_injective hn,combine_surjective hn⟩

theorem restricted_cyclic (n : ℕ) : IsCyclic (restricted n) := by
  unfold restricted
  infer_instance

theorem signs_cyclic (n : ℕ) : IsCyclic (signs n) := by
  unfold signs
  infer_instance

theorem restricted_size (hn : 2 ≤ n) : (Nat.card (restricted n) : ℤ) = mPrime n := by
  rw [restricted,Nat.card_zpowers]
  exact exact_order (defect_bound n hn).1.le (restricted_order hn)

theorem signs_size (n : ℕ) : (Nat.card (signs n) : ℤ) = multiplier n := by
  rw [signs,Nat.card_zpowers]
  exact exact_order (multiplier_pos n).le (sign_order n)

theorem toric_size (hn : 2 ≤ n) :
    (Nat.card (Toric n) : ℤ) = multiplier n * mPrime n := by
  rw [← Nat.card_congr (splitProjective hn).toEquiv, Nat.card_prod, Nat.cast_mul,
    restricted_size hn,signs_size,mul_comm]

theorem grade_size (n : ℕ) :
    (Nat.card (Subgroup.zpowers (gradeGen n)) : ℤ) = loopDegree n := by
  rw [Nat.card_zpowers]
  exact exact_order (degree_pos n).le (gradeGen_order n)

theorem diagonal_size (hn : 2 ≤ n) :
    (Nat.card (Diagonal n) : ℤ) = loopDegree n * (multiplier n * mPrime n) := by
  rw [← (Subgroup.zpowers (gradeGen n)).card_mul_index,Subgroup.index_eq_card,
    Nat.cast_mul,grade_size]
  rw [toric_size hn]

theorem restricted_odd (hn : 2 ≤ n) (ho : n%2 = 1) : restricted n = ⊤ := by
  have hη : multiplier n = 1 := by simp [multiplier,row,ho,odd]
  apply top_le_iff.mp
  intro g _
  obtain ⟨a,b,rfl⟩ := projective_generators hn g
  have hs := (sign_order n b).mpr (by rw [hη]; exact one_dvd _)
  rw [hs,mul_one (restrictedGen n ^ a)]
  exact Subgroup.mem_zpowers_iff.mpr ⟨a,rfl⟩

theorem sign_even (he : n%2 ≠ 1) :
    (chi n (projectSign n) : ℂ) = -1 := by
  rw [chi_sign, show multiplier n = 2 by simp [multiplier,row,he,even]]
  exact zeta_two

theorem restricted_iff (hn : 2 ≤ n) (g : Toric n) :
    g ∈ restricted n ↔ g ^ mPrime n = 1 := by
  constructor
  · intro hg
    obtain ⟨a,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [← zpow_mul (restrictedGen n), zpow_mul' (restrictedGen n), restricted_annihilator hn,
      one_zpow (α := Toric n)]
  obtain ⟨a,b,rfl⟩ := projective_generators hn g
  intro h
  rw [mul_zpow (restrictedGen n ^ a),← zpow_mul (restrictedGen n),
    ← zpow_mul (projectSign n)] at h
  have hb := ((projective_kernel hn _ _).mp h).2
  have hm := (m_multiplier n).mul_left b
  rw [mul_one] at hm
  rw [(sign_order n b).mpr (hm.dvd_iff.mp hb), mul_one (restrictedGen n ^ a)]
  exact Subgroup.mem_zpowers_iff.mpr ⟨a,rfl⟩

theorem restricted_unique (hn : 2 ≤ n) (H : Subgroup (Toric n))
    (hH : (Nat.card H:ℤ) = mPrime n) : H = restricted n := by
  have hpos : 0 < Nat.card (restricted n) := by
    exact_mod_cast ((restricted_size hn).symm ▸ (defect_bound n hn).1 : (0:ℤ) < Nat.card (restricted n))
  have := (Nat.card_pos_iff.mp hpos).2
  apply Subgroup.eq_of_le_of_card_ge
  · intro g hg
    rw [restricted_iff hn,← hH,zpow_natCast]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨g,hg⟩ : H)))
  exact_mod_cast (restricted_size hn).trans hH.symm |>.le

end MirrorPeriods.Index

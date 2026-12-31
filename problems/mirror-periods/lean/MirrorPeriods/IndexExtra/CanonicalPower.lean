module

public import MirrorPeriods.IndexExtra.QuotientBundle
public import MirrorPeriods.IndexExtra.CharacterImage

/-!
# The plurigenera of the free quotient
-/

@[expose] public section
namespace MirrorPeriods.Index

variable {n k : ℕ}

/-- The k-fold tensor power of the weighted residue, multiplied by a constant. -/
noncomputable def canonicalTensor (n k : ℕ) (c : ℂ) : TensorValues n k :=
  fun x _ v => c * volumePower x v

theorem canonical_regular (hn : 2 ≤ n) (k : ℕ) (c : ℂ) :
    RegularTensor (canonicalTensor n k c) :=
  regular_tensor_of_coefficient hn (regular_constant c) fun _ _ _ => rfl

theorem canonical_graded (n k : ℕ) (c : ℂ) : GradingInvariant (canonicalTensor n k c) := by
  intro x hx z v
  rw [canonicalTensor,canonicalTensor,scale_volumePower]

theorem character_power (hn : 2 ≤ n) (k : ℕ) :
    (∀ g : Diagonal n, project n g ∈ restricted n → (chi n (project n g):ℂ)^k = 1) ↔
      index n ∣ (k:ℤ) := by
  rw [← restricted_character hn]
  constructor
  · intro h r
    obtain ⟨g,hg⟩ := (show Function.Surjective (project n) from QuotientGroup.mk'_surjective _) r.val
    change chi n r.val ^ (k:ℤ) = 1
    rw [← hg,zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_one,h g (hg.symm ▸ r.property)]
  intro h g hg
  have he : chi n (project n g) ^ (k:ℤ) = 1 := h ⟨_,hg⟩
  rw [zpow_natCast] at he
  rw [← Units.val_pow_eq_pow_val,he,Units.val_one]

theorem canonical_diagonal (hn : 2 ≤ n) (k : ℕ) {c : ℂ} (hc : c ≠ 0) :
    DiagonalInvariant (canonicalTensor n k c) ↔ index n ∣ (k:ℤ) := by
  rw [← character_power hn]
  constructor
  · intro h g hg
    obtain ⟨x,hx⟩ := free_point hn
    have he := h x hx g hg (fun _ => tangentBasis hn x)
    rw [canonicalTensor,canonicalTensor,diagonal_volumePower] at he
    apply mul_right_cancel₀ (volumePower_basis hn x k)
    rw [one_mul,mul_left_cancel₀ hc he]
  intro h x hx g hg v
  rw [canonicalTensor,canonicalTensor,diagonal_volumePower,h g hg,one_mul]

theorem RegularForm.pullback_constant {F : QuotientValues n k}
    (h : RegularForm F) (hn : 2 ≤ n) :
    ∃ c : ℂ, pullback F = canonicalTensor n k c := by
  have hs := ((orbitInvariant_iff hn _).mp (pullback_invariant hn F)).1
  obtain ⟨c,hc,_⟩ := ((regular_pullback_iff hn _).mp h).constant hn hs
  exact ⟨c,funext fun x => funext fun hx => funext (hc x hx)⟩

theorem RegularForm.pullback_nonzero {F : QuotientValues n k}
    (h : RegularForm F) (hn : 2 ≤ n) (hf : F ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ pullback F = canonicalTensor n k c := by
  obtain ⟨c,hc⟩ := h.pullback_constant hn
  refine ⟨c,?_,hc⟩
  rintro rfl
  apply hf
  funext q v
  rw [← pullback_rep hn F q,hc,canonicalTensor,zero_mul]; rfl

/-- Every nonzero global regular top tensor trivializes its line. -/
theorem RegularForm.nowhere {F : QuotientValues n k} (h : RegularForm F)
    (hn : 2 ≤ n) (hf : F ≠ 0) : NowhereVanishing F := by
  obtain ⟨c,hc,he⟩ := h.pullback_nonzero hn hf
  intro q
  refine ⟨fun _ => tangentBasis hn q.rep,?_⟩
  rw [← pullback_rep hn F q,he,canonicalTensor]
  exact mul_ne_zero hc (volumePower_basis hn q.rep k)

theorem RegularForm.divides {F : QuotientValues n k} (h : RegularForm F)
    (hn : 2 ≤ n) (hf : F ≠ 0) : index n ∣ (k:ℤ) := by
  obtain ⟨c,hc,he⟩ := h.pullback_nonzero hn hf
  apply (canonical_diagonal hn _ hc).mp
  rw [← he]
  exact ((orbitInvariant_iff hn _).mp (pullback_invariant hn F)).2

theorem volume_descends_iff (hn : 2 ≤ n) (k : ℕ) :
    (∃! F : QuotientValues n k, RegularForm F ∧ pullback F = canonicalTensor n k 1) ↔
      index n ∣ (k:ℤ) := by
  rw [regular_descends_iff hn,canonical_diagonal hn k one_ne_zero]
  exact ⟨fun h => h.2.2,fun hd => ⟨canonical_regular hn k 1,canonical_graded _ _ _,hd⟩⟩

/-- Triviality of the k-th canonical power on the free quotient. -/
def CanonicalTrivial (n k : ℕ) : Prop :=
  ∃ F : QuotientValues n k, RegularForm F ∧ NowhereVanishing F

theorem canonical_trivial_iff (hn : 2 ≤ n) (k : ℕ) :
    CanonicalTrivial n k ↔ index n ∣ (k:ℤ) := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact hF.divides hn (h.nonzero hn)
  intro hd
  obtain ⟨F,⟨hF,he⟩,_⟩ := (volume_descends_iff hn k).mpr hd
  refine ⟨F,hF,?_⟩
  intro q
  refine ⟨fun _ => tangentBasis hn q.rep,?_⟩
  rw [← pullback_rep hn F q,he,canonicalTensor,one_mul]
  exact volumePower_basis hn q.rep k

theorem nonzero_section_iff (hn : 2 ≤ n) (k : ℕ) :
    (∃ F : QuotientValues n k, RegularForm F ∧ F ≠ 0) ↔ index n ∣ (k:ℤ) := by
  constructor
  · rintro ⟨F,hF,h⟩
    exact hF.divides hn h
  intro hd
  obtain ⟨F,hF,h⟩ := (canonical_trivial_iff hn k).mpr hd
  exact ⟨F,hF,h.nonzero hn⟩

theorem descent_character (hn : 2 ≤ n) (k : ℕ) :
    CanonicalTrivial n k ↔ ∀ g : restricted n, restrictedChi n g ^ k = 1 := by
  simp only [canonical_trivial_iff hn,← restricted_character hn,zpow_natCast]

theorem descent_charges (hn : 2 ≤ n) (k : ℕ) :
    CanonicalTrivial n k ↔ Clears (multiplier n * k) (mirrorCharges n) :=
  (canonical_trivial_iff hn k).trans (quotient_order hn _).symm

/-- The geometric period is taken over the actual regular top forms on the
free open quotient. Its definition contains no group order or gcd. -/
noncomputable def openIndex (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ CanonicalTrivial n k}

theorem least_canonical (hn : 2 ≤ n) :
    IsLeast {k : ℕ | 0 < k ∧ CanonicalTrivial n k} (index n).toNat := by
  have hi := index_pos hn
  constructor
  · refine ⟨by omega,?_⟩
    rw [canonical_trivial_iff hn,Int.toNat_of_nonneg hi.le]
  rintro k ⟨hk,ht⟩
  have he := Int.le_of_dvd (show (0:ℤ) < k from by omega) ((canonical_trivial_iff hn k).mp ht)
  omega

theorem open_index (hn : 2 ≤ n) : (openIndex n : ℤ) = index n := by
  rw [openIndex,(least_canonical hn).csInf_eq,Int.toNat_of_nonneg (index_pos hn).le]

theorem open_index_least (hn : 2 ≤ n) :
    IsLeast {k : ℕ | 0 < k ∧ CanonicalTrivial n k} (openIndex n) := by
  rw [openIndex,(least_canonical hn).csInf_eq]
  exact least_canonical hn

end MirrorPeriods.Index

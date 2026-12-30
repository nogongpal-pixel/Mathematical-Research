import K3.ConeGeometry
import K3.Anchored
open Filter Set Posture
open scoped Topology
noncomputable section
namespace K3.Cone
variable {k : ℕ}

/-! There are finitely many target representatives which suffice to compute
the exact conjugate at *all* off-grid labels. This uses only active sets
and compactness. We need no a priori list of polygon vertices. -/

/-- The two lists encode the face and all ties in the true diagram. -/
def signature (k : ℕ) (y : Boundary) : (Fin 4 → Prop) × (Point k → Prop) :=
  (fun i => y i = 0, fun a => Convergence.U k y = pairing (coord a) y + weight a)

private theorem keep_nonneg {u v : ℝ} (h : 0 ≤ u) (h' : u = 0 → v = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ (1+t)*u - t*v := by
  rcases h.eq_or_lt with hu | hu
  · simp [h' hu.symm, hu.symm]
  have hlim : Tendsto (fun t : ℝ => (1+t)*u - t*v) (𝓝 0) (𝓝 u) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add hi).mul
        (tendsto_const_nhds (x := u))).sub (hi.mul (tendsto_const_nhds (x := v)))
  exact (hlim.eventually_const_lt hu).mono fun _ hlt => hlt.le

private theorem pairing_extend {y z w : Boundary} {t : ℝ}
    (hw : ∀ i, w i = (1+t)*y i - t*z i) (X : Ambient) :
    pairing X w = (1+t)*pairing X y - t*pairing X z := by
  unfold pairing
  rw [mul_left_comm (1+t) (2:ℝ), mul_left_comm t (2:ℝ), ← mul_sub,
    Finset.mul_sum _ _ (1+t), Finset.mul_sum _ _ t, ← Finset.sum_sub_distrib]
  refine congrArg (2 * ·) (Finset.sum_congr rfl ?_)
  intro i _
  rw [hw i]
  ring


theorem signature_zero {y z : Boundary} (hs : signature k y = signature k z)
    (i : Fin 4) : y i = 0 ↔ z i = 0 :=
  iff_of_eq (congrFun (congrArg Prod.fst hs) i)

theorem signature_active {y z : Boundary} (hs : signature k y = signature k z)
    (a : Point k) :
    Convergence.U k y = pairing (coord a) y + weight a ↔
    Convergence.U k z = pairing (coord a) z + weight a :=
  iff_of_eq (congrFun (congrArg Prod.snd hs) a)

/-- Every supporting point can be replaced by any other point with the
same face and active labels. Extrapolating a short distance past y preserves
all inequalities. -/
theorem replace_support [NeZero k] {y z : Boundary} {X : Ambient}
    (hs : signature k y = signature k z)
    (hy : Convergence.U k y = pairing X y + Convergence.V k X) :
    Convergence.U k z = pairing X z + Convergence.V k X := by
  have hcoord : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 ≤ (1+t)*y i - t*z i :=
    eventually_all.mpr fun i => keep_nonneg (y.nonneg i) (signature_zero hs i).mp
  let slack (a : Point k) (p : Boundary) :=
    pairing (coord a) p + weight a - Convergence.U k p
  have hcost : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a : Point k, 0 ≤ (1+t)*slack a y - t*slack a z := by
    refine eventually_all.mpr fun a => keep_nonneg (sub_nonneg.mpr (Convergence.U_le a y)) ?_
    exact fun h => sub_eq_zero.mpr ((signature_active hs a).mp (sub_eq_zero.mp h).symm).symm
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htc,hts⟩ := (hpos.and ((hcoord.and hcost).filter_mono nhdsWithin_le_nhds)).exists
  let f : Ambient := fun i => (1+t)*y i - t*z i
  have hf : f ∈ simplexBoundary (Fin 4) := by
    refine ⟨⟨htc, ?_⟩, ?_⟩
    · simp only [f, Finset.sum_sub_distrib, ← Finset.mul_sum, y.sum_eq_one, z.sum_eq_one]
      ring
    · obtain ⟨i,hi⟩ := y.exists_eq_zero
      exact ⟨i, by simp [f, hi, (signature_zero hs i).mp hi]⟩
  let w : Boundary := SimplexBoundary.mk f hf
  have hw (i) : w i = (1+t)*y i - t*z i := rfl
  have hu : (1+t)*Convergence.U k y - t*Convergence.U k z ≤ Convergence.U k w := by
    obtain ⟨a, ha⟩ := Convergence.U_attain k w
    rw [ha, pairing_extend hw]
    specialize hts a
    unfold slack at hts
    linarith only [hts]
  have h := Convergence.feasible k X w
  rw [pairing_extend hw] at h
  apply le_antisymm (Convergence.feasible k X z)
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [h,hu,hy,congrArg (t * ·) hy]

/-- One representative of each realized signature, independent of X. -/
theorem finite_representatives (k : ℕ) :
    ∃ s : Finset Boundary, ∀ y : Boundary, ∃ z ∈ s, signature k y = signature k z := by
  classical
  let R := Set.range (signature k)
  let pick : R → Boundary := fun a => Classical.choose a.2
  have hp (a : R) : signature k (pick a) = a.val := Classical.choose_spec a.2
  have fin := Set.finite_range pick
  refine ⟨fin.toFinset, fun y => ?_⟩
  let c : R := ⟨signature k y, y, rfl⟩
  exact ⟨pick c, fin.mem_toFinset.mpr ⟨c,rfl⟩, (hp c).symm⟩

theorem support_exists (k : ℕ) [NeZero k] (X : Ambient) :
    ∃ y, Convergence.U k y = pairing X y + Convergence.V k X := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((Convergence.U_lipschitz k).continuous.sub (Convergence.continuous_pairing X)).continuousOn
  have hv : Convergence.V k X ≤ Convergence.U k y - pairing X y :=
    ciSup_le fun z => hy (mem_univ z)
  exact ⟨y, le_antisymm (Convergence.feasible k X y) (by linarith only [hv])⟩

theorem exists_supports (k : ℕ) [NeZero k] :
    ∃ s : Finset Boundary, ∀ X : Ambient, ∃ y ∈ s,
      Convergence.U k y = pairing X y + Convergence.V k X := by
  obtain ⟨s, hs⟩ := finite_representatives k
  refine ⟨s, fun X => ?_⟩
  obtain ⟨y,hy⟩ := support_exists k X
  obtain ⟨z,hz,he⟩ := hs y
  exact ⟨z,hz,replace_support he hy⟩

theorem pairing_swap (X : Ambient) (y : Boundary) (i j : Fin 4) :
    pairing X (Equiv.swap i j • y) - pairing X y = -2 * (X i - X j) * (y i - y j) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Equiv.swap_self, show Equiv.refl (Fin 4) = (1 : Equiv.Perm (Fin 4)) from rfl, one_smul]; ring
  unfold pairing
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]),
    Finset.sum_eq_zero fun m hm => ?_]
  · simp only [SimplexBoundary.smul_apply, Equiv.swap_inv, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    ring
  · simp only [Finset.mem_erase] at hm
    simp [SimplexBoundary.smul_apply, Equiv.swap_inv,
      Equiv.swap_apply_of_ne_of_ne hm.2.1 hm.1]

theorem support_on_face (k : ℕ) [NeZero k] (i : Fin 4)
    (X : Ambient) (hm : ∀ j, X j ≤ X i) :
    ∃ y : Boundary, y i = 0 ∧ Convergence.U k y = pairing X y + Convergence.V k X := by
  obtain ⟨z,hz⟩ := support_exists k X
  obtain ⟨j,hj⟩ := z.exists_eq_zero
  have hh := pairing_swap X z i j
  rw [hj, sub_zero] at hh
  have hs := mul_nonneg (sub_nonneg.mpr (hm j)) (z.nonneg i)
  refine ⟨Equiv.swap i j • z, by simp [SimplexBoundary.smul_apply, Equiv.swap_inv, hj],
    le_antisymm (Convergence.feasible k X _) ?_⟩
  rw [Convergence.U_smul]
  linarith only [hz,hh,hs]

/-- A single finite list inside the specified face computes V on its
entire dual sector, including points with more than one maximal coordinate. -/
theorem exists_face_supports (k : ℕ) [NeZero k] (i : Fin 4) :
    ∃ s : Finset Boundary, (∀ y ∈ s, y i = 0) ∧
      ∀ X : Ambient, (∀ j, X j ≤ X i) → ∃ y ∈ s,
        Convergence.U k y = pairing X y + Convergence.V k X := by
  classical
  obtain ⟨s, hs⟩ := finite_representatives k
  refine ⟨s.filter fun y => y i = 0, fun y hy => (Finset.mem_filter.mp hy).2, fun X hm => ?_⟩
  obtain ⟨y,hi,hy⟩ := support_on_face k i X hm
  obtain ⟨z,hz,he⟩ := hs y
  exact ⟨z,Finset.mem_filter.mpr ⟨hz,(signature_zero he i).mp hi⟩,replace_support he hy⟩

theorem along_max (p q : Point k) (i : Fin 4)
    (hp : ∀ j, p j ≤ p i) (hq : ∀ j, q j ≤ q i)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (j : Fin 4) :
    along p q u j ≤ along p q u i := by
  have h (a : Point k) (ha : a j ≤ a i) : coord a j ≤ coord a i :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ha) (Nat.cast_nonneg k)
  exact add_le_add (mul_le_mul_of_nonneg_left (h p (hp j)) (sub_nonneg.mpr hu'))
    (mul_le_mul_of_nonneg_left (h q (hq j)) hu)

theorem along_affine (p q : Point k) (u : ℝ) (y : Boundary) :
    Convergence.U k y - pairing (along p q u) y =
    Convergence.U k y - pairing (coord p) y - u * projection p q y := by
  rw [pairing_along, projection]
  ring

end K3.Cone

module

public import MirrorPeriods.Walk.Faces

/-!
# Heard periods, face lattices and distinct affine shapes
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

variable {n : ℕ}

def Irreducible (P : RealPoly) : Prop := ∀ x y : Z, ∃ k, 0 < probability P k (y-x)

def PeriodTwo (P : RealPoly) : Prop :=
  (∀ k, 0 < probability P k 0 → 2 ∣ k) ∧ 0 < probability P 2 0

theorem period_two (b : Bits n) : PeriodTwo (W b) := by
  constructor
  · intro k hk
    have h := parity b k hk
    change (0 : ℤ) % 2 = _ at h
    omega
  apply (probability_pos_iff (W b) 2 (is_walk b) 0).mpr
  let x := pin - dir 2
  have hm : (↑(W b).coeff.support : Set Z) = Set.range (step b) := by
    rw [support_W,support_set]
  have hx : x ∈ (↑(W b).coeff.support : Set Z) := hm.symm ▸ basic_mem b 2
  have hy : -x ∈ (↑(W b).coeff.support : Set Z) := hm.symm ▸ neg_mem (basic_mem b 2)
  refine ⟨![⟨x,hx⟩,⟨-x,hy⟩],?_⟩
  simp [endpoint,Fin.sum_univ_two]

theorem one_parameters :
    (A (fun _ : Fin 1 => false),B (fun _ : Fin 1 => false)) = (6,1) ∧
    (A (fun _ : Fin 1 => true),B (fun _ : Fin 1 => true)) = (4,3) := by
  decide +kernel

theorem one_shapes :
    IsGreatest (Ratios (body (W (fun _ : Fin 1 => false)))) 7 ∧
    IsGreatest (Ratios (body (W (fun _ : Fin 1 => true)))) (7/3) := by
  have h₀ := congrArg Prod.snd one_parameters.1
  have h₁ := congrArg Prod.snd one_parameters.2
  dsimp only at h₀ h₁
  rw [body_W,body_W]
  constructor
  · simpa [ratio,h₀,T] using largest (fun _ : Fin 1 => false)
  simpa [ratio,h₁,T] using largest (fun _ : Fin 1 => true)

def HeldRegular (d : ℕ) (P : RealPoly) : Prop :=
  BGM P ∧ PeriodOne P ∧ P.coeff.support.card = 2 * 3^(d+2) + 1 ∧
    (∀ z ∈ P.coeff.support, P.coeff z = (stepCount d + 1)⁻¹) ∧
    AddSubgroup.closure (P.coeff.support : Set Z) = ⊤ ∧
    ((body P).extremePoints ℝ).ncard = 12

/-- The two complete families, with a common labelled face poset. -/
theorem families (d : ℕ) :
    ∃ f g : Fin (2^d) → RealPoly,
      (∀ i, Regular d (f i) ∧ Irreducible (f i) ∧ PeriodTwo (f i) ∧
        HeldRegular d (g i) ∧ Irreducible (g i) ∧ body (g i) = body (f i)) ∧
      (∀ i j, (∀ m, probability (f i) m 0 = probability (f j) m 0) ∧
        (∀ m, probability (g i) m 0 = probability (g j) m 0) ∧
        (SameAffineShape (f i) (f j) ↔ i = j) ∧
        (SameAffineShape (g i) (g j) ↔ i = j) ∧
        Nonempty (Faces (body (f i)) ≃o Faces (body (f j))) ∧
        Nonempty (Faces (body (g i)) ≃o Faces (body (g j)))) := by
  let e : Bits d ≃ Fin (2^d) := Fintype.equivFinOfCardEq (by simp [Bits])
  refine ⟨fun i => W (e.symm i), fun i => held (e.symm i), ?_, ?_⟩
  · intro i
    have h := regular (e.symm i)
    have k := held_regular (e.symm i)
    exact ⟨h,irreducible _ h.1 h.2.2.2.1,period_two _,k,
      irreducible _ k.1 k.2.2.2.2.1,body_held _⟩
  intro i j
  exact ⟨same_return_probability _ _, (held_same _ _).1,
    (affine_shape _ _).trans e.symm.injective.eq_iff,
    (held_affine_shape _ _).trans e.symm.injective.eq_iff,face_lattice _ _⟩

end MirrorPeriods.Walk


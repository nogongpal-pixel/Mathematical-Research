module

public import MirrorPeriods.Walk.Slices

/-!
# Adding a holding step without changing the polytope
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

variable {n : ℕ}

def stepCount (n : ℕ) : ℝ := 2 * 3^(n+2)

def hold (N : ℝ) (P : RealPoly) : RealPoly :=
  (N+1)⁻¹ • (N • P + 1)

def held (b : Bits n) : RealPoly := hold (stepCount n) (W b)

theorem stepCount_pos (n : ℕ) : 0 < stepCount n := by
  unfold stepCount; positivity

theorem hold_binomial (N : ℝ) (P : RealPoly) (m : ℕ) :
    returns (hold N P) m = ((N+1)⁻¹)^m *
      ∑ j ∈ range (m+1), (m.choose j : ℝ) * (N^j * returns P j) := by
  simp only [returns,hold,smul_pow,add_pow,one_pow,mul_one,← nsmul_eq_mul',
    AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply,
    Finsupp.finsetSum_apply,smul_eq_mul]
  simp only [nsmul_eq_mul]

theorem support_excludes_zero (b : Bits n) : (0 : Z) ∉ (W b).coeff.support := by
  rw [support_W,support_law]
  rintro h
  obtain ⟨⟨s,c⟩,_,he⟩ := mem_image.mp h
  have hz := congrFun he 2
  cases s <;> simp [step,top_height] at hz

theorem held_coeff (b : Bits n) (z : Z) :
    (held b).coeff z =
      if z ∈ insert 0 (W b).coeff.support then (stepCount n+1)⁻¹ else 0 := by
  simp only [held,hold,AddMonoidAlgebra.coeff_smul,AddMonoidAlgebra.coeff_add,
    Finsupp.smul_apply,Finsupp.add_apply,smul_eq_mul,AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,mem_insert]
  by_cases hz : z = 0
  · subst z
    simp [Finsupp.notMem_support_iff.mp (support_excludes_zero b)]
  by_cases hx : z ∈ (W b).coeff.support
  · have he : (W b).coeff z = (stepCount n)⁻¹ := (regular b).2.2.1 z hx
    simp [he,hx,Ne.symm hz, (stepCount_pos n).ne']
  simp [hz,Ne.symm hz,hx,Finsupp.notMem_support_iff.mp hx]

theorem support_held (b : Bits n) :
    (held b).coeff.support = insert 0 (W b).coeff.support := by
  ext z
  have hs : 0 < stepCount n + 1 := add_pos (stepCount_pos _) one_pos
  simp only [Finsupp.mem_support_iff,held_coeff,ite_ne_right_iff,
    and_iff_left (inv_pos.mpr hs).ne']

theorem body_held (b : Bits n) : body (held b) = body (W b) := by
  have hi := interior_subset (s := body (W b)) (is_walk b).2.2.2.1
  simp only [body,support_held, coe_insert]
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (Set.image_mono (Set.subset_insert _ _)))
  rintro _ ⟨z,hz,rfl⟩
  rcases Set.mem_insert_iff.mp hz with rfl|h
  · rwa [map_zero]
  exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ h)

theorem held_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (b : Bits n) (f : Z → M) :
    (∑ z ∈ (held b).coeff.support, (held b).coeff z • f z) =
      (stepCount n+1)⁻¹ • (f 0 + stepCount n •
        ∑ z ∈ (W b).coeff.support, (W b).coeff z • f z) := by
  rw [support_held,sum_insert (support_excludes_zero b),smul_add,← mul_smul,
    Finset.smul_sum]
  simp only [held_coeff,mem_insert_self,ite_true]
  congr 1
  refine sum_congr rfl (fun z hz => ?_)
  have he : (W b).coeff z = (stepCount n)⁻¹ := (regular b).2.2.1 z hz
  rw [ite_eq_left (mem_insert_of_mem hz),he,smul_smul, mul_assoc,
    mul_inv_cancel₀ (stepCount_pos n).ne',mul_one]

theorem held_is_walk (b : Bits n) : BGM (held b) := by
  obtain ⟨_,ht,hs,hi,hm,hc⟩ := is_walk b
  have hN := stepCount_pos n
  have hD := add_pos hN (one_pos : (0 : ℝ) < 1)
  refine ⟨?_,?_,?_,body_held b ▸ hi,?_,?_⟩
  case refine_5 =>
    intro L hL
    have he := held_sum b (fun z => (L (vec z))^2)
    simp only [map_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,smul_eq_mul] at he
    rw [he]
    exact mul_pos (inv_pos.mpr hD) (mul_pos hN (hc L hL))
  · intro z
    rw [held_coeff]
    exact iteInduction (fun _ => (inv_pos.mpr hD).le) (fun _ => le_rfl)
  · have he := held_sum b (fun _ => (1:ℝ))
    simp only [smul_eq_mul,mul_one,ht] at he
    rw [he,add_comm 1,inv_mul_cancel₀ hD.ne']
  · intro z
    simp [held_coeff,Finsupp.mem_support_iff, hs]
  simpa only [map_zero,hm,smul_zero,add_zero] using held_sum b vec

def PeriodOne (P : RealPoly) : Prop :=
  ∀ d : ℕ, (∀ m : ℕ, 0 < m → 0 < probability P m 0 → d ∣ m) → d = 1

theorem period_one (b : Bits n) : PeriodOne (held b) := by
  have h1 : 0 < probability (held b) 1 0 := by
    rw [paths,pow_one,held_coeff, ite_eq_left (mem_insert_self _ _)]
    exact inv_pos.mpr (add_pos (stepCount_pos _) one_pos)
  exact fun d hd => Nat.eq_one_of_dvd_one (hd 1 Nat.one_pos h1)

theorem held_regular (b : Bits n) :
    BGM (held b) ∧ PeriodOne (held b) ∧
      (held b).coeff.support.card = 2 * 3^(n+2) + 1 ∧
      (∀ z ∈ (held b).coeff.support, (held b).coeff z = (stepCount n + 1)⁻¹) ∧
      AddSubgroup.closure ((held b).coeff.support : Set Z) = ⊤ ∧
      ((body (held b)).extremePoints ℝ).ncard = 12 := by
  obtain ⟨_,hc,_,hg,hv⟩ := regular b
  rw [support_held,body_held,card_insert_of_notMem (support_excludes_zero _),hc]
  refine ⟨held_is_walk b,period_one b,rfl,?_,?_,hv⟩
  · exact fun z hz => (held_coeff b z).trans (ite_eq_left hz)
  rw [coe_insert]
  exact top_unique (hg ▸ AddSubgroup.closure_mono (Set.subset_insert 0 (↑(W b).coeff.support : Set Z)))

theorem held_same (b c : Bits n) :
    (∀ m, probability (held b) m 0 = probability (held c) m 0) ∧
    (SameShape (held b) (held c) ↔ b = c) := by
  constructor
  · intro m
    rw [← returns_eq,← returns_eq,held,held,hold_binomial,hold_binomial,returns_W b c]
  simpa only [SameShape,body_held] using shape_iff b c

end MirrorPeriods.Walk

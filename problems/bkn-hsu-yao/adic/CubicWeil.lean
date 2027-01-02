/-
Model ID: GPT-6 (exact ID unavailable)
The Weil group of Q₅ in its prime-to-5 cyclotomic description,
and its action on the three roots of X³ - 5.
-/
import LocalFrobenius
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
namespace BKN.Five.Local
open Filter Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

def inertia : Subgroup Γ where
  carrier := {g | ∀ m : ℕ, ¬ 5 ∣ m → ∀ x : L, x ^ m = 1 → g x = x}
  one_mem' := fun _ _ _ _ => rfl
  mul_mem' := fun {g _} hg hh m hm x hx =>
    (congrArg g (hh m hm x hx)).trans (hg m hm x hx)
  inv_mem' := fun {g} hg m hm x hx =>
    g.injective ((g.apply_symm_apply x).trans (hg m hm x hx).symm)

lemma power_preserved (g : Γ) {x : L} {m : ℕ} (hx : x ^ m = 1) :
    (g x) ^ m = 1 :=
  (map_pow g x m).symm.trans ((congrArg g hx).trans (map_one g))

instance : inertia.Normal :=
  ⟨fun _ hn g m hm x hx => (congrArg g (hn m hm (g⁻¹ x) (power_preserved g⁻¹ hx))).trans
      (g.apply_symm_apply x)⟩

lemma torsion_power (g : Γ) {x : L} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1) :
    ∃ i : ℕ, g x = x ^ i :=
  let ⟨k,hk,he⟩ := IsPrimitiveRoot.exists_pos hx hm
  letI : NeZero k := ⟨hk.ne'⟩
  let ⟨i,_,hi⟩ := he.eq_pow_of_pow_eq_one (power_preserved g he.pow_eq_one)
  ⟨i,hi.symm⟩

lemma torsion_comm (g h : Γ) {x : L} {m : ℕ} (hm : m ≠ 0) (hx : x ^ m = 1) :
    g (h x) = h (g x) := by
  obtain ⟨i,hi⟩ := torsion_power g hm hx
  obtain ⟨j,hj⟩ := torsion_power h hm hx
  rw [hj, map_pow, hi, map_pow, hj, ← pow_mul, ← pow_mul, mul_comm i]

theorem comm_inertia (g h : Γ) : ⁅g,h⁆ ∈ inertia :=
  fun m hm x hx =>
    have h' := torsion_comm g h (show m ≠ 0 from fun e => hm (e ▸ dvd_zero 5))
        (power_preserved g⁻¹ (power_preserved h⁻¹ hx))
    h'.trans ((congrArg h (g.apply_symm_apply (h⁻¹ x))).trans (h.apply_symm_apply x))

def Fr := Classical.choose exists_frob
theorem arithmetic : IsFrob Fr := Classical.choose_spec exists_frob

/-- Weil subgroup as an abstract group. On this subgroup an open
stabilizer in the Krull topology is open for the finer Weil topology. -/
def W := inertia ⊔ Subgroup.zpowers Fr
def I : Subgroup W := inertia.subgroupOf W
instance : I.Normal := Subgroup.normal_subgroupOf
def frobenius : W := ⟨Fr, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
def geometric : W := frobenius⁻¹

open Polynomial

def cubic : F[X] := X ^ 3 - C 5


theorem irreducible : Irreducible cubic := by
  have hd : cubic.natDegree = 3 := natDegree_X_pow_sub_C
  apply irreducible_of_degree_le_three_of_not_isRoot (hd.symm ▸ (show 3 ∈ Finset.Icc (1:ℕ) 3 by decide))
  intro x h
  rw [IsRoot,cubic,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero] at h
  have e := congrArg Padic.valuation h
  have v : (5:F).valuation = 1 := by
    simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p := 5))
  rw [Padic.valuation_pow, v, Nat.cast_ofNat] at e
  omega

abbrev Roots := cubic.rootSet L
theorem split : cubic.Splits (algebraMap F L) := IsAlgClosed.splits_codomain _
local instance : Fact (cubic.Splits (algebraMap F L)) := ⟨split⟩

theorem cardinal : Fintype.card Roots = 3 :=
  (card_rootSet_eq_natDegree irreducible.separable split).trans natDegree_X_pow_sub_C

def actionRoots : Γ →* Equiv.Perm Roots :=
  (Gal.galActionHom cubic L).comp (Gal.restrict cubic L)

theorem on_root (g : Γ) (x : Roots) : (actionRoots g x : L) = g x :=
  Gal.galActionHom_restrict cubic L g x

theorem transitive (x y : Roots) : ∃ g : Γ, actionRoots g x = y :=
  letI := Gal.galAction_isPretransitive cubic L irreducible
  let ⟨σ,hσ⟩ := MulAction.exists_smul_eq cubic.Gal x y
  let ⟨g,hg⟩ := Gal.restrict_surjective cubic L σ
  ⟨g,(congrArg (fun t : cubic.Gal => t • x) hg).trans hσ⟩

theorem equation (x : Roots) : (x:L) ^ 3 = 5 := by
  have hx := (mem_rootSet.mp x.property).2
  simpa only [cubic, map_sub,map_pow,aeval_X, aeval_C,map_ofNat,sub_eq_zero] using hx

theorem nonzero (x : Roots) : (x:L) ≠ 0 := by
  intro e
  have h := equation x
  rw [e,zero_pow (by decide : 3 ≠ 0)] at h
  exact (by norm_num : (5:L) ≠ 0) h.symm

theorem ratio (x y : Roots) : ((x:L)/(y:L)) ^ 3 = 1 := by
  rw [div_pow,equation,equation,div_self (by norm_num : (5 : L) ≠ 0)]

lemma frob_fixed_ratio {u : L} (h : u ^ 3 = 1) (he : Fr u = u) : u = 1 := by
  have h₁ := (arithmetic 3 (by decide) u h).symm.trans he
  have h₂ : u ^ 6 = 1 := by
    rw [show 6 = 3 * 2 by rfl, pow_mul, h, one_pow]
  rw [show 6 = 5 + 1 by rfl, pow_succ,h₁,← pow_two] at h₂
  have h₃ := h
  rw [show 3 = 2 + 1 by rfl,pow_succ,h₂,one_mul] at h₃
  exact h₃

theorem unique_fixed (x y : Roots) (hx : actionRoots Fr x = x) (hy : actionRoots Fr y = y) :
    x = y := by
  have e : Fr ((x:L)/(y:L)) = (x:L)/(y:L) := by
    rw [map_div₀, ← on_root, ← on_root, hx, hy]
  exact Subtype.ext ((div_eq_one_iff_eq (nonzero y)).mp (frob_fixed_ratio (ratio x y) e))

theorem fixed : ∃ x : Roots, actionRoots Fr x = x := by
  let x := (Fintype.equivFinOfCardEq cardinal).symm 0
  let u := Fr (x:L) / (x:L)
  have h : u ^ 3 = 1 := by
    simpa only [on_root] using ratio (actionRoots Fr x) x
  have e : Fr (x:L) = u * (x:L) := (div_mul_cancel₀ _ (nonzero x)).symm
  have hr : u ^ 2 * (x:L) ∈ Roots := by
    refine mem_rootSet.mpr ⟨irreducible.ne_zero,?_⟩
    rw [cubic,map_sub,map_pow,aeval_X,aeval_C,map_ofNat, mul_pow, equation, ← pow_mul,mul_comm 2 3,pow_mul,h,one_pow,one_mul,sub_self]
  refine ⟨⟨_,hr⟩, Subtype.ext ((on_root _ _).trans ?_)⟩
  change Fr (u ^ 2 * (x:L)) = u ^ 2 * (x:L)
  rw [map_mul, map_pow, arithmetic _ (by decide : ¬ 5 ∣ 3) _ h, e, ← mul_assoc, ← pow_mul, ← pow_succ, show 5 * 2 + 1 = 3 * 3 + 2 by rfl, pow_add, pow_mul, h, one_pow, one_mul]

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 1 2
abbrev r : S := Equiv.swap 0 1 * t

def base : Roots := Classical.choose fixed
theorem base_fixed : actionRoots Fr base = base := Classical.choose_spec fixed
def enumerate : Roots ≃ Fin 3 :=
  let e := Fintype.equivFinOfCardEq cardinal
  e.trans (Equiv.swap (e base) 0)

theorem base_zero : enumerate base = 0 := Equiv.swap_apply_left _ _

def perm : Γ →* S := enumerate.permCongrHom.toMonoidHom.comp actionRoots

theorem perm_apply (g : Γ) (i : Fin 3) :
    perm g i = enumerate (actionRoots g (enumerate.symm i)) := rfl

theorem perm_move (i j : Fin 3) : ∃ g : Γ, perm g i = j :=
  let ⟨g,hg⟩ := transitive (enumerate.symm i) (enumerate.symm j)
  ⟨g,(congrArg enumerate hg).trans (enumerate.apply_symm_apply j)⟩

lemma transposition_check : ∀ q : S, q 0 = 0 → q 1 ≠ 1 → q = t := by decide
lemma rotation_check : ∀ q : S, q 0 = 1 → ⁅t,q⁆ = r := by decide
lemma rotate_again : ⁅t,r⁆ = r := by decide

theorem perm_fr : perm Fr = t :=
  have zero : enumerate.symm 0 = base := enumerate.symm_apply_eq.mpr base_zero.symm
  have h0 : perm Fr 0 = 0 := (congrArg (fun x => enumerate (actionRoots Fr x)) zero).trans
    ((congrArg enumerate base_fixed).trans base_zero)
  have h1 : perm Fr 1 ≠ 1 := fun e =>
    have hx : actionRoots Fr (enumerate.symm 1) = enumerate.symm 1 :=
      enumerate.injective (e.trans (enumerate.apply_symm_apply 1).symm)
    have β := unique_fixed _ _ hx base_fixed
    (by decide : (1:Fin 3) ≠ 0) ((enumerate.apply_symm_apply 1).symm.trans
      ((congrArg enumerate β).trans base_zero))
  transposition_check (perm Fr) h0 h1

def quotient : W →* S := perm.comp W.subtype

theorem rotation_inertia : ∃ s : W, s ∈ I ∧ quotient s = r :=
  let ⟨g,hg⟩ := perm_move 0 1
  have hi := comm_inertia Fr g
  ⟨⟨⁅Fr,g⁆, Subgroup.mem_sup_left hi⟩, hi, (map_commutatorElement perm Fr g).trans
      ((congrArg (fun p : S => ⁅p,perm g⁆) perm_fr).trans (rotation_check _ hg))⟩

theorem commutation : ∃ s : W, s ∈ I ∧ quotient s = r ∧ ∀ χ : W →* ℂˣ, χ s = 1 :=
  let ⟨s,_,hs⟩ := rotation_inertia
  have hr : quotient ⁅frobenius,s⁆ = r :=
    (map_commutatorElement quotient frobenius s).trans
      ((congrArg₂ (fun x y : S => ⁅x,y⁆) perm_fr hs).trans rotate_again)
  ⟨⁅frobenius,s⁆,comm_inertia Fr s.1,hr,fun χ => (map_commutatorElement χ _ _).trans
    (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))⟩

theorem all_perms : ∀ q : S, q = 1 ∨ q = r ∨ q = r*r ∨ q = t ∨ q = t*r ∨ q = t*r*r :=
  by decide

theorem onto : Function.Surjective quotient := by
  obtain ⟨s,_,hs⟩ := rotation_inertia
  have hf : quotient frobenius = t := perm_fr
  intro q
  rcases all_perms q with e|e|e|e|e|e
  · exact ⟨1, (map_one quotient).trans e.symm⟩
  · exact ⟨s,hs.trans e.symm⟩
  · exact ⟨s*s,(map_mul _ _ _).trans ((congrArg₂ (· * ·) hs hs).trans e.symm)⟩
  · exact ⟨frobenius,hf.trans e.symm⟩
  · exact ⟨frobenius*s,(map_mul _ _ _).trans ((congrArg₂ (· * ·) hf hs).trans e.symm)⟩
  · exact ⟨frobenius*s*s,by rw [map_mul,map_mul,hf,hs,e]⟩

theorem continuous_quotient : IsLocallyConstant (fun g : W => quotient g) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun w =>
    have he : ∀ᶠ y : Γ in 𝓝 w.1, ∀ x : Roots, y (x:L) = w.1 (x:L) :=
      eventually_all.mpr fun x => nearby w.1 (x:L)
    ((continuous_subtype_val.tendsto w).eventually he).mono fun _ hg =>
      congrArg (fun q => enumerate.permCongr q) (Equiv.Perm.ext fun x =>
        Subtype.ext ((on_root _ _).trans ((hg x).trans (on_root _ _).symm)))

end BKN.Five.Local
#print axioms BKN.Five.Local.irreducible
#print axioms BKN.Five.Local.comm_inertia
#print axioms BKN.Five.Local.onto
#print axioms BKN.Five.Local.continuous_quotient
#print axioms BKN.Five.Local.commutation

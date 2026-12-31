module

public import MirrorPeriods.Walk.Family

/-!
# Path probabilities for a finitely supported law on the lattice
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk


/-- The independent product law on actual finite words in the step support. -/
abbrev Path (P : RealPoly) (m : ℕ) := Fin m → ↥P.coeff.support

variable (P : RealPoly) (m : ℕ)

def massOf (w : Path P m) : ℝ := ∏ i, P.coeff (w i)

def endpoint (w : Path P m) : Z := ∑ i, (w i : Z)

def probability (z : Z) : ℝ :=
  ∑ w : Path P m, if endpoint P m w = z then massOf P m w else 0

theorem path_positive (hp : BGM P) (w : Path P m) : 0 < massOf P m w := by
  exact prod_pos fun i _ => lt_of_le_of_ne (hp.1 _) (Finsupp.mem_support_iff.mp (w i).property).symm

theorem path_total (hp : BGM P) : ∑ w : Path P m, massOf P m w = 1 := by
  have he := Fintype.prod_sum (κ := fun _ : Fin m => ↥P.coeff.support)
    (fun _ v => P.coeff v)
  simpa only [sum_coe_sort, hp.2.1, prod_const_one, massOf] using he.symm

/-- Every endpoint probability is a coefficient of the step polynomial. -/
theorem paths (z : Z) : probability P m z = (P^m).coeff z := by
  have he := Fintype.prod_sum (κ := fun _ : Fin m => ↥P.coeff.support)
    (fun _ v => AddMonoidAlgebra.single v.val (P.coeff v))
  have hs : ∑ v : ↥P.coeff.support, AddMonoidAlgebra.single v.val (P.coeff v) = P := by
    rw [sum_coe_sort P.coeff.support (fun v => AddMonoidAlgebra.single v (P.coeff v))]
    exact AddMonoidAlgebra.sum_coeff_single P
  simp only [hs,prod_const,card_univ,Fintype.card_fin] at he
  rw [he]
  simp only [probability,endpoint,massOf,AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  rfl

theorem returns_eq : returns P m = probability P m 0 := by
  exact (paths P m 0).symm

theorem probability_pos_iff (hp : BGM P) (z : Z) :
    0 < probability P m z ↔ ∃ w : Path P m, endpoint P m w = z := by
  constructor
  · intro h
    by_contra! hn
    simp [probability, hn] at h
  rintro ⟨w, rfl⟩
  refine sum_pos' ?_ ⟨w,mem_univ _,?_⟩
  · exact fun i _ => iteInduction (fun _ => (path_positive P m hp i).le) (fun _ => le_rfl)
  simpa using path_positive P m hp w

theorem reach (hp : BGM P) (z : Z) (hz : z ∈ AddSubgroup.closure (P.coeff.support : Set Z)) :
    ∃ r : ℕ, ∃ w : Path P r, endpoint P r w = z := by
  refine AddSubgroup.closure_induction (p := fun z _ => ∃ r, ∃ w : Path P r, endpoint P r w = z)
    ?_ ?_ ?_ ?_ hz
  · intro x hx
    refine ⟨1,fun _ => ⟨x,hx⟩,?_⟩
    simp [endpoint]
  · exact ⟨0,Fin.elim0,by simp [endpoint]⟩
  · rintro x y _ _ ⟨j,w,rfl⟩ ⟨k,v,rfl⟩
    refine ⟨j+k,Fin.append w v,?_⟩
    simp only [endpoint, Fin.sum_univ_add,Fin.append_left,Fin.append_right]
  rintro x _ ⟨r,w,rfl⟩
  have hs (v : ↥P.coeff.support) : -v.val ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff, hp.2.2.1]
    exact Finsupp.mem_support_iff.mp v.property
  refine ⟨r,fun i => ⟨_,hs (w i)⟩,?_⟩
  simp [endpoint]

theorem irreducible (hp : BGM P)
    (hg : AddSubgroup.closure (P.coeff.support : Set Z) = ⊤) (x y : Z) :
    ∃ k, 0 < probability P k (y-x) := by
  obtain ⟨k,hk⟩ := reach P hp (y-x) (by rw [hg]; exact AddSubgroup.mem_top _)
  exact ⟨k,(probability_pos_iff P k hp _).mpr hk⟩

theorem same_return_probability {n : ℕ} (b c : Bits n) (k : ℕ) :
    probability (W b) k 0 = probability (W c) k 0 := by
  rw [← returns_eq, ← returns_eq, returns_W b c]

end MirrorPeriods.Walk

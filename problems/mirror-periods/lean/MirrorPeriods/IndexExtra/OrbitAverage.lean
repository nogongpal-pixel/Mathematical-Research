module

public import MirrorPeriods.IndexExtra.AffineChart

/-!
# Nonvanishing local semi-invariants by finite orbit interpolation
-/

@[expose] public section
namespace MirrorPeriods.Index

open MvPolynomial Finset

variable {n k : ℕ} {j : Coord n} {x : Cone n}

structure Twisted (k : ℕ) (a : Cone n → ℂ) : Prop where
  scale : ∀ (u : ℂˣ) x, a (u • x) = a x
  linear : ∀ g : Diagonal n, project n g ∈ restricted n →
    ∀ x, a (g • x) * (chi n (project n g) : ℂ)^k = a x

section
variable [Fintype (restricted n)]

noncomputable def projectAverage (k : ℕ) (hj : weight j = 1) (p : ConePoly n)
    (q : Hypersurface n) : ℂ :=
  ∑ r : restricted n, (restrictedChi n r : ℂ)^k * eval (affinePoint hj (r • q)) p

theorem projectAverage_transform (k : ℕ) (hj : weight j = 1) (p : ConePoly n)
    (q : Hypersurface n) (s : restricted n) :
    projectAverage k hj p (s • q) * (restrictedChi n s : ℂ)^k = projectAverage k hj p q := by
  unfold projectAverage
  rw [sum_mul]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight s)
    (fun r : restricted n => (restrictedChi n r : ℂ)^k * eval (affinePoint hj (r • q)) p))
  apply sum_congr rfl
  intro r _
  simp only [Equiv.coe_mulRight,map_mul,Units.val_mul,mul_smul,mul_pow]
  ring

theorem projectAverage_twisted (k : ℕ) (hj : weight j = 1) (p : ConePoly n) :
    Twisted k (fun x => projectAverage k hj p (point x)) := by
  constructor
  · intro u x
    exact congrArg _ ((point_eq (u • x) x).mpr ⟨u,rfl⟩)
  intro g hg x
  exact projectAverage_transform k hj p (point x) ⟨_,hg⟩

theorem projectAverage_regular (k : ℕ) (hj : weight j = 1) (p : ConePoly n) :
    RegOn (coordChart j) (fun x => projectAverage k hj p (point x)) := by
  unfold projectAverage
  apply reg_sum univ (f := fun r x =>
    (restrictedChi n r : ℂ)^k * eval (affinePoint hj (r • point x)) p)
  intro r
  exact (reg_constant _ _).mul (RegOn.eval p (affinePoint_regular hj r))

theorem projectAverage_value (k : ℕ) (hj : weight j = 1) (p : ConePoly n)
    (q : Hypersurface n) (h : ∀ r : restricted n, r ≠ 1 →
      eval (affinePoint hj (r • q)) p = 0) :
    projectAverage k hj p q = eval (affinePoint hj q) p := by
  classical
  rw [projectAverage,sum_eq_single 1]
  · simp
  · intro r _ hr
    rw [h r hr,mul_zero]
  simp

end

theorem twisted_exists (hn : 2 ≤ n) (k : ℕ) (hj : weight j = 1)
    (hx : x ∈ coordChart j) (h : OffPairs x.coord) :
    ∃ a : Cone n → ℂ, Twisted k a ∧ RegOn (coordChart j) a ∧ a x ≠ 0 := by
  have : Finite (restricted n) := restricted_finite hn
  let _ := Fintype.ofFinite (restricted n)
  let u : restricted n → Ambient n := fun r => affinePoint hj (r • point x)
  have hs (r : restricted n) (hr : r ≠ 1) : u r ≠ u 1 := by
    simp only [u,one_smul]
    exact fun he => hr (affinePoint_free hn hj hx h he)
  obtain ⟨p,hp,he⟩ := separate_finite u 1 hs
  refine ⟨_,projectAverage_twisted k hj p,projectAverage_regular k hj p,?_⟩
  rw [projectAverage_value _ _ _ _ he]
  simpa only [u,one_smul] using hp

variable {a : Cone n → ℂ} {y : Cone n}

theorem Twisted.nonzero (ha : Twisted k a) (t : Transport x y) (hx : a x ≠ 0) :
    a y ≠ 0 := by
  obtain ⟨u,g,hg,rfl⟩ := t.decompose
  rw [ha.scale]
  exact left_ne_zero_of_mul ((ha.linear g hg x).symm ▸ hx)

def frameOpen (j : Coord n) (a : Cone n → ℂ) : Set (QuotientPoints n) :=
  quotientPoint '' (freeCone n ∩ (coordChart j ∩ {x | a x ≠ 0}))

theorem Twisted.above (ha : Twisted k a) (j : Coord n) :
    above (frameOpen j a) = freeCone n ∩ (coordChart j ∩ {x | a x ≠ 0}) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hj,hxy⟩,he⟩
    obtain ⟨t⟩ := (quotientPoint_eq _ _).mp he.symm
    exact ⟨t.off hx,(coordChart_iff t).mpr hj,ha.nonzero t hxy⟩
  exact fun h => ⟨_,h,rfl⟩

theorem Twisted.isOpen (ha : Twisted k a) (hr : RegOn (coordChart j) a) :
    QuotientOpen (frameOpen j a) := by
  rw [QuotientOpen,ha.above]
  exact coneOpen_free.inter ((coordChart_open j).nonzero hr)

theorem frameOpen_sub (j : Coord n) (a : Cone n → ℂ) :
    frameOpen j a ⊆ openLocus n := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨openPoint x hx.1,rfl⟩

end MirrorPeriods.Index

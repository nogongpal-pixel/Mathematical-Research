/-
Model ID: GPT-6 (exact ID unavailable)
Only unitary auxiliary parameters are needed in the minimal-Levi test.
-/
import Witness
import Unitary
noncomputable section
namespace BKN.Five
open Filter Topology Scalars

lemma finiteZero (c : ℕ → ℂ) (N : ℕ) (hc : ∀ n, N < n → c n = 0)
    (h : ∀ z : Circle, PowSum c z 0) : ∀ n, c n = 0 :=
  let p : Polynomial ℂ := ∑ n ∈ Finset.range (N+1), Polynomial.C (c n) * Polynomial.X^n
  let hs (x : ℂ) : PowSum c x (p.eval x) :=
    by
      simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X_pow]
      exact hasSum_sum_of_ne_finset_zero (s := Finset.range (N+1)) fun n hn =>
        let ht := mt Finset.mem_range.mpr hn
        by rw [hc n (by omega), zero_mul]
  let hi := (Locality.infiniteArc isOpen_univ (Set.mem_univ (1:Circle))).image
    Circle.coe_injective.injOn
  let he : p = 0 := p.eq_zero_of_infinite_isRoot
    (Set.Infinite.mono (s := (fun z : Circle => (z:ℂ)) '' Set.univ) (by
      rintro _ ⟨z,_,rfl⟩
      exact HasSum.unique (hs z) (h z)) hi)
  uniqueZero c (Eventually.of_forall fun z =>
    (show p.eval z = 0 by rw [he, Polynomial.eval_zero]) ▸ hs z)

def InRect (f : Series ℂ) : Prop :=
  ∀ d k l, 2*d < k ∨ 4*d < l → f d k l = 0

lemma backNZ (i k : ℕ) (c : ℕ → ℂ) (h : back 0 i k c ≠ 0) :
    ∃ x, k = i+x ∧ c x ≠ 0 :=
  match i,k with
  | 0,k => ⟨k,(Nat.zero_add _).symm,h⟩
  | _+1,0 => False.elim (h rfl)
  | i+1,k+1 =>
    let ⟨x,hx,hn⟩ := backNZ i k c h
    ⟨x,by omega,hn⟩

lemma InRect.factor {f : Series ℂ} (h : InRect f) {a : ℂ} (ha : a ≠ 0)
    (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 4) : InRect ((data a ha).factor i j f)
  | 0,k,l,e => h 0 k l e
  | d+1,k,l,e =>
    let hz : back 0 i k (fun x => back 0 j l (f d x)) = 0 :=
      Classical.byContradiction fun hn =>
        let ⟨x,_,hx⟩ := backNZ i k _ hn
        let ⟨y,_,hy⟩ := backNZ j l _ hx
        hy (h d x y (by omega))
    (congrArg (f (d+1) k l - ·) hz).trans ((sub_zero _).trans (h _ _ _ e))

lemma InRect.euler {f : Series ℂ} (h : InRect f) {a : ℂ} (ha : a ≠ 0) :
    InRect ((data a ha).euler f) :=
  let h₁ := (h.factor ha 0 2 (by decide) (by decide)).factor ha 1 0 (by decide) (by decide)
  let h₂ := (h₁.factor ha 1 1 (by decide) (by decide)).factor ha 1 2 (by decide) (by decide)
  let h₃ := (h₂.factor ha 1 3 (by decide) (by decide)).factor ha 1 4 (by decide) (by decide)
  (h₃.factor ha 1 2 (by decide) (by decide)).factor ha 2 2 (by decide) (by decide)

lemma torusGridZero {f : Series ℂ} (hf : InRect f) (d : ℕ)
    (h : ∀ v w : Circle, GridSum (f d) v w 0) : ∀ k l, f d k l = 0 :=
  let vanish (w : Circle) : ∀ k, val (f d k) w = 0 :=
    finiteZero (fun k => val (f d k) w) (2*d)
      (fun k hk =>
        let he : f d k = fun _ => 0 := funext fun l => hf d k l (.inl hk)
        by change val (f d k) w = 0; rw [he]; exact (sumZero _).value)
      (fun v =>
        let ⟨r,hr,hs⟩ := h v w
        (show (fun k => val (f d k) w) = r from funext fun k => (hr k).value).symm ▸ hs)
  fun k => finiteZero (f d k) (4*d) (fun l hl => hf d k l (.inr hl)) fun w =>
    let ⟨_,hr,_⟩ := h 1 w
    ((hr k).value.symm.trans (vanish w k)) ▸ hr k

/-- Laurent equality tested only with both auxiliary parameters on the unit circle. -/
def CirclePasses (U : Set Space) (χ : Character) : Prop :=
  ∃ (s : Finset Expo) (p : Expo → ℂ),
    ∀ Y Z : Circle, ∀ᶠ X : ℂ in 𝓝[≠] 0,
      ∃ (b : ℕ → ℂ) (z : ℂ), (∀ d, HasSum (term U χ Y Z d) (b d)) ∧
        HasSum (fun d => b d * X^d) z ∧ z * torusInverse χ X Y Z = laurent s p X Y Z

def normalized (χ : Character) : Series ℂ :=
  open Classical in
  if Unramified χ then (data (valueAtFive χ) (central χ uniformizer).ne_zero).euler
    (coeff (valueAtFive χ)) else coeff (valueAtFive χ)

lemma normalizedRect (χ : Character) : InRect (normalized χ) :=
  let h : InRect (coeff (valueAtFive χ)) := outsideRect _
  by
    unfold normalized
    split
    · exact h.euler _
    · exact h

lemma normalizeExpansion (χ : Character) (u v w z : ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : HasSum (fun d => torusShell (valueAtFive χ) v⁻¹ w⁻¹ d * (u*v*w^2)^d) z) :
    Expansion (normalized χ) u v w (z * torusInverse χ (u*v*w^2) v⁻¹ w⁻¹) :=
  let e := expand (h.congr_fun (shellTransport (valueAtFive χ) u v w hv hw))
  by
    unfold normalized torusInverse
    split
    · rw [inverseTransport u v w hv hw]
      exact e.euler _
    · rw [mul_one]
      exact e

lemma circleVanish (χ : Character) (h : CirclePasses integralBox χ) :
    ∃ D : ℕ, ∀ d, D ≤ d → ∀ k l, normalized χ d k l = 0 :=
  let ⟨s,p,H⟩ := h
  let t := s.image reindex
  let B := t.sup (fun i => i.1.toNat)
  ⟨B+1, fun d hd => torusGridZero (normalizedRect χ) d fun v w =>
    let hv := Circle.coe_ne_zero v
    let hw := Circle.coe_ne_zero w
    let hn : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 := eventually_mem_nhdsWithin
    let lim : Tendsto (fun u : ℂ => u*(v:ℂ)*(w:ℂ)^2) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa only [zero_mul, id_eq] using
          ((tendsto_id (α := ℂ) (x := 𝓝 0)).mul_const (v:ℂ)).mul_const ((w:ℂ)^2)),
        hn.mono fun _ hu => mul_ne_zero (mul_ne_zero hu hv) (pow_ne_zero _ hw)⟩
    let ev : ∀ᶠ u : ℂ in 𝓝[≠] 0,
        Expansion (normalized χ) u v w (laurent t (p ∘ reindex) u v w) :=
      (lim.eventually (H v⁻¹ w⁻¹)).mono fun u ⟨_,z,hb,hs,he⟩ =>
        let hc := hs.congr_fun (fun j => congrArg (· * (u*(v:ℂ)*(w:ℂ)^2)^j)
          ((signedSum χ v⁻¹ w⁻¹ j).unique (hb j)))
        let hc' := normalizeExpansion χ u v w z hv hw (by simpa only [Circle.coe_inv] using hc)
        let he' : z * torusInverse χ (u*(v:ℂ)*(w:ℂ)^2) (v:ℂ)⁻¹ (w:ℂ)⁻¹ =
            laurent t (p ∘ reindex) u v w :=
          (by simpa only [Circle.coe_inv, transport s p u v w hv hw] using he)
        he' ▸ hc'
    let hi (i : Expo) (his : i ∈ t) : i.1 < (d:ℤ) :=
      let hu : i.1.toNat ≤ B := Finset.le_sup (f := fun j => j.1.toNat) his
      by omega
    let hz := laurentBound (fun n => evalGrid (normalized χ n) v w) t (p ∘ reindex) v w
      (ev.mono fun _ he => he.canonical) d hi
    let ⟨_,_,hr,_⟩ := ev.exists
    ((hr d).value.symm.trans hz) ▸ hr d⟩

theorem circleFails (χ : Character) : ¬ CirclePasses integralBox χ :=
  let a := valueAtFive χ
  let ha : a ≠ 0 := (central χ uniformizer).ne_zero
  let bad := (data a ha).obstruction (coeff a) ⟨coeff₁ a ha, coeff₂ a ha⟩
  fun h =>
    let hv := circleVanish χ h
    by
      unfold normalized at hv
      split at hv
      · exact bad (.inl hv)
      · exact bad (.inr hv)

end BKN.Five
#print axioms BKN.Five.circleFails

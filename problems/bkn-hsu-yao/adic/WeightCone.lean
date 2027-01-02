/- Model ID: GPT-6 (exact ID unavailable) -/
import Pinning

/-! Compute the weights from the dual action itself and form their nonnegative real span. -/
noncomputable section
namespace BKN.Five.Split
open Binary Matrix
open scoped NNReal

set_option maxHeartbeats 800000

def wt : Slots → Expo
  | .inl i => (1, (1:ℤ) - i.val, 0)
  | .inr i => (1, 0, (2:ℤ) - i.val)

def IsWeight (a : Expo) : Prop :=
  ∃ p : Binary.Space, p ≠ 0 ∧
    ∀ q : T ℂ, representation (dualTorus q) p = (character a q : ℂ) • p

theorem act_coords (q : T ℂ) (v : Slots → ℂ) (i : Slots) :
    basisMap.symm (representation (dualTorus q) (basisMap v)) i =
      (character (wt i) q : ℂ) * v i := by
  obtain ⟨x,y,z⟩ := q
  rw [restriction, LinearEquiv.symm_apply_apply, Binary.frobenius, mulVec_diagonal]
  cases i <;> simp [eigen_eq _ _ _ y.ne_zero, eigen_eq _ _ _ z.ne_zero, wt, character]

/-- No assumption of a prescribed list of eigencharacters. -/
theorem weight_iff (a : Expo) : IsWeight a ↔ ∃ i : Slots, wt i = a := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨v,rfl⟩ := basisMap.surjective p
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp (fun h : v = 0 => hp (h ▸ map_zero basisMap))
    refine ⟨i, char_injective (funext fun q => Units.ext ?_)⟩
    apply mul_right_cancel₀ hi
    rw [← act_coords, he, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  · rintro ⟨i,rfl⟩
    refine ⟨basisMap (Pi.single i 1), ?_, fun q => ?_⟩
    · intro h
      have hv := basisMap.injective (h.trans (map_zero _).symm)
      simpa using congrFun hv i
    · apply basisMap.symm.injective
      funext j
      rw [act_coords, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h : j = i <;> simp [h]

abbrev V := ℝ × ℝ × ℝ
def realify (a : Expo) : V := ((a.1:ℝ), (a.2.1:ℝ), (a.2.2:ℝ))

def pair (v x : V) : ℝ := v.1 * x.1 + v.2.1 * x.2.1 + v.2.2 * x.2.2

def cone : Submodule ℝ≥0 V := Submodule.span ℝ≥0 (realify '' {a : Expo | IsWeight a})

def polar (C : Submodule ℝ≥0 V) : Set V :=
  {v | ∀ x ∈ C, 0 ≤ pair v x}

def dualLattice : Set Expo := {a | realify a ∈ polar cone}

theorem pair_on_lattice (a b : Expo) : pair (realify a) (realify b) = dot a b := by
  simp [realify, pair, eval_dot]

private theorem pair_scale (v x : V) (r : ℝ≥0) : pair v (r • x) = (r:ℝ) * pair v x := by
  simp [pair, NNReal.smul_def]
  ring

private theorem pair_add (v x y : V) : pair v (x + y) = pair v x + pair v y := by
  simp [pair]
  ring

theorem polar_span (S : Set V) (v : V) :
    v ∈ polar (Submodule.span ℝ≥0 S) ↔ ∀ x ∈ S, 0 ≤ pair v x := by
  refine ⟨fun h x hx => h x (Submodule.subset_span hx), fun h x hx => ?_⟩
  induction hx using Submodule.span_induction
  · exact h _ ‹_›
  · simp [pair]
  · rw [pair_add]
    exact add_nonneg ‹_› ‹_›
  · rw [pair_scale]
    exact mul_nonneg (NNReal.coe_nonneg _) ‹_›

theorem cone_test (v : V) : v ∈ polar cone ↔ ∀ i, 0 ≤ pair v (realify (wt i)) := by
  rw [cone, polar_span]
  refine ⟨fun h i => h _ ⟨wt i, (weight_iff _).mpr ⟨i,rfl⟩,rfl⟩, ?_⟩
  rintro h _ ⟨a,ha,rfl⟩
  obtain ⟨i,rfl⟩ := (weight_iff a).mp ha
  exact h i

private theorem lst {r : ℕ} (a : ℤ) :
    a ∈ evenWeights r ↔ ∃ i : Index r, (r:ℤ) - i.val = a := by
  simp only [evenWeights, bind_pure_comp, List.map_eq_map, List.map_map, Function.comp_apply, List.mem_map, List.mem_range, Index, Fin.exists_iff, exists_prop]

theorem dual_eq (k l m : ℤ) : (k,l,m) ∈ dualLattice ↔ Highest.signedDual k l m := by
  change realify _ ∈ polar cone ↔ _
  rw [cone_test]
  simp [pair_on_lattice, eval_dot, wt, Highest.signedDual, lst]
  norm_cast

theorem polar_bounds (k l m : ℝ) :
    (k,l,m) ∈ polar cone ↔ |l| ≤ k ∧ 2 * |m| ≤ k := by
  rw [cone_test]
  norm_num [Index, Fin.forall_fin_succ, pair, realify, wt]
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, abs_le, abs_le, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  constructor <;> intro h <;> repeat' first | constructor | linarith

def highestWeight (i : Fin 5) : Expo :=
  ((Highest.weight i).1, (Highest.weight i).2.1, (Highest.weight i).2.2)

theorem generators_ok (i : Fin 5) : Dominant (highestWeight i) ∧ highestWeight i ∈ dualLattice := by
  simp only [highestWeight, dominant, dual_eq]
  rw [Highest.signed_word]
  exact ⟨⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩, [i], by simp [Highest.total]⟩

theorem generator_character {K : Type*} [Field K] [CharZero K] (i : Fin 5) :
    Highest.Realizes K (Highest.shape i) ∧
    ∀ q : T K, Highest.omega (torus q) i *ᵥ Highest.vector (Highest.shape i) =
      (character (highestWeight i) q : K) • Highest.vector (Highest.shape i) := by
  refine ⟨Highest.realizes i, fun q => ?_⟩
  change Highest.rep (Highest.shape i) (q.1,Highest.scaling q.2.1,Highest.scaling q.2.2) *ᵥ _ = _
  rw [Highest.highest]
  simp [character, highestWeight, Highest.weight]

private theorem edge (i : Slots) : realify (wt i) ∈ cone :=
  Submodule.subset_span ⟨_,(weight_iff _).mpr ⟨i,rfl⟩,rfl⟩

private theorem h_edge (x : ℝ) : (|x|,x,0) ∈ cone := by
  rcases le_total 0 x with h | h
  · have hx := cone.smul_mem (⟨x,h⟩:ℝ≥0) (edge (.inl 0))
    simpa [realify, wt, NNReal.smul_def, abs_of_nonneg h] using hx
  · have hx := cone.smul_mem (⟨-x,neg_nonneg.mpr h⟩:ℝ≥0) (edge (.inl 2))
    norm_num [realify, wt, NNReal.smul_def, abs_of_nonpos h, Index] at hx ⊢
    exact hx

private theorem v_edge (x : ℝ) : (|x|/2,0,x) ∈ cone := by
  rcases le_total 0 x with h | h
  · have hx := cone.smul_mem (⟨x/2,div_nonneg h zero_le_two⟩:ℝ≥0) (edge (.inr 0))
    simpa [realify, wt, NNReal.smul_def, abs_of_nonneg h] using hx
  · have hx := cone.smul_mem (⟨-x/2,div_nonneg (neg_nonneg.mpr h) zero_le_two⟩:ℝ≥0) (edge (.inr 4))
    norm_num [realify, wt, NNReal.smul_def, abs_of_nonpos h, Index] at hx ⊢
    exact hx

theorem cone_bounds (d i j : ℝ) :
    (d,i,j) ∈ cone ↔ 2 * |i| + |j| ≤ 2 * d := by
  constructor
  · intro h
    have ht (l m : ℝ) (hl : |l| ≤ 2) (hm : 2 * |m| ≤ 2) : 0 ≤ 2*d + l*i + m*j :=
      (polar_bounds _ _ _).mpr ⟨hl,hm⟩ _ h
    have h₁ := ht 2 1 (by norm_num) (by norm_num)
    have h₂ := ht 2 (-1) (by norm_num) (by norm_num)
    have h₃ := ht (-2) 1 (by norm_num) (by norm_num)
    have h₄ := ht (-2) (-1) (by norm_num) (by norm_num)
    rcases abs_choice i with hi|hi <;> rcases abs_choice j with hj|hj <;> linarith
  · intro h
    have h₀ : 0 ≤ d - |i| - |j|/2 := by linarith
    have hc := cone.smul_mem (⟨_,h₀⟩:ℝ≥0) (edge (.inl 1))
    have hu := cone.add_mem (cone.add_mem (h_edge i) (v_edge j)) hc
    norm_num [NNReal.smul_def, realify, wt, Index] at hu
    simpa [show |i| + |j| / 2 + (d - |i| - |j| / 2) = d by ring] using hu

theorem pointed {x : V} (hx : x ∈ cone) (hy : -x ∈ cone) : x = 0 := by
  obtain ⟨d,i,j⟩ := x
  simp [cone_bounds] at hx hy
  have hi := abs_nonneg i
  have hj := abs_nonneg j
  exact Prod.ext (show d = 0 by linarith) (Prod.ext (abs_eq_zero.mp (by linarith)) (abs_eq_zero.mp (by linarith)))

theorem closed_cone : IsClosed (cone : Set V) := by
  have he : (cone : Set V) = {x : V | 2 * |x.2.1| + |x.2.2| ≤ 2 * x.1} :=
    Set.ext fun x => cone_bounds x.1 x.2.1 x.2.2
  rw [he]
  exact isClosed_le (by fun_prop) (by fun_prop)

end BKN.Five.Split
#print axioms BKN.Five.Split.weight_iff
#print axioms BKN.Five.Split.dual_eq
#print axioms BKN.Five.Split.polar_bounds
#print axioms BKN.Five.Split.generators_ok
#print axioms BKN.Five.Split.generator_character
#print axioms BKN.Five.Split.cone_bounds
#print axioms BKN.Five.Split.pointed
#print axioms BKN.Five.Split.closed_cone

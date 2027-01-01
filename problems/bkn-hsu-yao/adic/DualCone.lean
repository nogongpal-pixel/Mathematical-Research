/-
Model ID: GPT-6 (exact ID unavailable)
Generate the coordinate algebra by testing the two weight strings.
-/
import Counterexample
noncomputable section
namespace BKN.Five.HY
open Filter Topology

def Dual (k l m : ℕ) : Prop :=
  (∀ a ∈ evenWeights 1, 0 ≤ (k:ℤ) + l * a) ∧
  (∀ b ∈ evenWeights 2, 0 ≤ (k:ℤ) + m * b)

theorem dual_iff (k l m : ℕ) : Dual k l m ↔ Bounds.Generated k l m := by
  have e : evenWeights 1 = [1,0,-1] := by decide
  have f : evenWeights 2 = [2,1,0,-1,-2] := by decide
  rw [Bounds.dual]
  simp only [Dual,e,f,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · intro h
    have a := h.1 (-1) (by simp)
    have b := h.2 (-2) (by simp)
    omega
  · intro h
    constructor
    · rintro a (rfl|rfl|rfl) <;> omega
    · rintro b (rfl|rfl|rfl|rfl|rfl) <;> omega

def entry (k : ℕ) (a b : List Idx) (g : G) : F :=
  (g.1:F)^k * (a.map (fun i => g.2.1 i.1 i.2)).prod *
    (b.map (fun j => g.2.2 j.1 j.2)).prod

def Coords : Set (G → F) :=
  {u | ∃ (k : ℕ) (a b : List Idx), Dual k a.length b.length ∧ u = entry k a b}

def coneRing : Subalgebra F regularRing where
  carrier := {v | Generated Coords v.val}
  algebraMap_mem' c := Generated.const c
  add_mem' := Generated.add
  mul_mem' := Generated.mul

private def FromBox (v : G → F) : Prop :=
  ∃ w, Generated BaseCoordinate w ∧ w ∘ project = v

private lemma combine {k : ℕ} {a b : List Idx} (h : FromBox (entry k a b))
    (r : ℕ) (s t : List Idx) (u : Space → F) (hu : BaseCoordinate u)
    (e : ∀ g, u (project g) = entry r s t g) :
    FromBox (entry (k+r) (s++a) (t++b)) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨_,hw.mul (.coord hu),funext fun g => ?_⟩
  change (w ∘ project) g * u (project g) = _
  rw [he,e]
  simp only [entry,pow_add,List.map_append,List.prod_append]
  ac_rfl

private lemma entry_box {k l m : ℕ} (h : Bounds.Generated k l m) :
    ∀ (a b : List Idx), a.length = l → b.length = m → FromBox (entry k a b) := by
  induction h with
  | origin =>
    intro a b ha hb
    rw [List.length_eq_zero_iff.mp ha,List.length_eq_zero_iff.mp hb]
    exact ⟨_,.const 1,by ext g; simp [entry]⟩
  | @one k l m i _ hi ih =>
    intro a b ha hb
    match i, a with
    | 0,a => exact combine (ih a b ha hb) 1 [] [] _ .z (fun g => by simp [entry,project])
    | 1,i::a =>
      exact combine (ih a b (by simp at ha; exact ha) hb) 1 [i] [] _ (.a i)
        (fun g => by simp [entry,project])
    | 1,[] => simp at ha
    | _+2,_ => omega
  | @two k l m i _ hi ih =>
    intro a b ha hb
    cases b with
    | nil => simp at hb
    | cons j b =>
      simp at hb
      match i, a with
      | 0,a => exact combine (ih a b ha hb) 2 [] [j] _ (.b j) (fun g => by simp [entry,project])
      | 1,i::a =>
        exact combine (ih a b (by simp at ha; exact ha) hb) 2 [i] [j] _ (.ab i j)
          (fun g => by simp [entry,project])
      | 2,i::i'::a =>
        exact combine (ih a b (by simp at ha; exact ha) hb) 2 [i,i'] [j] _ (.aab i i' j)
          (fun g => by simp [entry,project,mul_assoc])
      | 1,[] | 2,[] | 2,[_] => simp at ha
      | _+3,_ => omega

private lemma base_from_cone {u : Space → F} (h : BaseCoordinate u) :
    Generated Coords (u ∘ project) := by
  apply Generated.coord
  have d (k l m : ℕ) := (dual_iff k l m).trans (Bounds.dual k l m)
  cases h with
  | z => exact ⟨1,[],[],(d ..).mpr (by simp),by ext; simp [entry,project]⟩
  | a i => exact ⟨1,[i],[],(d ..).mpr (by simp),by ext; simp [entry,project]⟩
  | b j => exact ⟨2,[],[j],(d ..).mpr (by simp),by ext; simp [entry,project]⟩
  | ab i j => exact ⟨2,[i],[j],(d ..).mpr (by simp),by ext; simp [entry,project]⟩
  | aab i j k => exact ⟨2,[i,j],[k],(d ..).mpr (by simp),by ext; simp [entry,project,mul_assoc]⟩

private lemma from_cone {u : G → F} (h : Generated Coords u) : FromBox u := by
  induction h with
  | coord h =>
    obtain ⟨k,a,b,h,rfl⟩ := h
    exact entry_box ((dual_iff ..).mp h) a b rfl rfl
  | const c => exact ⟨_,.const c,rfl⟩
  | add _ _ h h' =>
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := h'
    exact ⟨_,hu.add hv,rfl⟩
  | mul _ _ h h' =>
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := h'
    exact ⟨_,hu.mul hv,rfl⟩

theorem cone_eq : coneRing = projectedRing := by
  apply le_antisymm
  · exact fun _ h => from_cone h
  · intro v hv
    obtain ⟨u,hu,he⟩ := hv
    change Generated Coords v.val
    rw [← he]
    exact hu.pull project (fun _ h => base_from_cone h)

def relative (A : Subalgebra F regularRing) : Subalgebra F regularRing :=
  (integralClosure A regularRing).restrictScalars F

def Inclusion (R : Subalgebra F regularRing) : Prop :=
  letI : TopologicalSpace (R →ₐ[F] F) :=
    TopologicalSpace.induced (fun x : R →ₐ[F] F => (x : R → F)) inferInstance
  ∃ χ : Character, SmoothTwist χ ∧
    ∀ f : (R →ₐ[F] F) → ℂ, HasCompactSupport f → (∀ p, ∀ᶠ q in 𝓝 p, f q = f p) →
      BorelTests (twist χ (fun g => f ((regularEval g).comp R.val)))

theorem no_cone_twist : ¬ Inclusion (relative coneRing) := by
  rw [cone_eq]
  rintro ⟨χ,hs,h⟩
  exact no_twist ⟨χ,hs,fun f hf => h f hf.1 hf.2⟩

end BKN.Five.HY
#print axioms BKN.Five.HY.dual_iff
#print axioms BKN.Five.HY.cone_eq
#print axioms BKN.Five.HY.no_cone_twist

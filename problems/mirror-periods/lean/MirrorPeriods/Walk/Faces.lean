module

public import MirrorPeriods.Walk.Scores
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The face lattice as an ordered family of sets of labels
-/

@[expose] public section
noncomputable section

namespace MirrorPeriods.Walk

variable {n : ℕ}

/-- The face poset of a polytope, using supporting hyperplanes, with ∅ and the body. -/
abbrev Faces (K : Set E) := {F : Set E | IsExposed ℝ K F}

def faceLabels (b : Bits n) (F : Set E) : Set (Bool × Edge) := vertex b ⁻¹' F

theorem range_hull (b : Bits n) :
    newton (law b) = convexHull ℝ (Set.range (vertex b)) := by
  rw [vertex_range,newton_corners]

theorem exposed_hull {S F : Set E} (hf : IsExposed ℝ (convexHull ℝ S) F) :
    F = convexHull ℝ (F ∩ S) := by
  let H := convexHull ℝ (F ∩ S)
  let T := {x ∈ convexHull ℝ S | x ∈ F → x ∈ H}
  have hs : S ⊆ T := fun x hx => ⟨subset_convexHull ℝ S hx,
    fun h => subset_convexHull ℝ _ ⟨h,hx⟩⟩
  have he := hf.isExtreme
  have ht : Convex ℝ T := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a c ha hc hac
    refine ⟨convex_convexHull ℝ S hx hy ha hc hac, ?_⟩
    rcases ha.eq_or_lt with rfl|ha
    · simpa [show c = 1 by simpa using hac] using hy'
    rcases hc.eq_or_lt with rfl|hc
    · simpa [show a = 1 by simpa using hac] using hx'
    intro h
    have hm : a • x + c • y ∈ openSegment ℝ x y := ⟨a,c,ha,hc,hac,rfl⟩
    exact convex_convexHull ℝ _ (hx' (he.left_mem_of_mem_openSegment hx hy h hm))
      (hy' (he.right_mem_of_mem_openSegment hx hy h hm)) ha.le hc.le hac
  exact Set.Subset.antisymm (fun _ hx => (convexHull_min hs ht (he.subset hx)).2 hx)
    (convexHull_min Set.inter_subset_left (hf.convex (convex_convexHull ℝ _)))

theorem face_recover (b : Bits n) {F : Set E} (hf : IsExposed ℝ (newton (law b)) F) :
    F = convexHull ℝ (vertex b '' faceLabels b F) := by
  rw [range_hull] at hf
  rw [faceLabels,Set.image_preimage_eq_inter_range,← exposed_hull hf]

theorem labels_order (b : Bits n) {F G : Set E}
    (hf : IsExposed ℝ (newton (law b)) F) (hg : IsExposed ℝ (newton (law b)) G) :
    faceLabels b F ⊆ faceLabels b G ↔ F ⊆ G := by
  refine ⟨fun h => ?_,Set.preimage_mono⟩
  rw [face_recover b hf,face_recover b hg]
  exact convexHull_mono (Set.image_mono h)

theorem label_test (b : Bits n) (L : Test) (D : StrongDual ℝ E)
    (hD : D.toLinearMap = heightScale b L) :
    faceLabels b (D.toExposed (newton (law b))) = winners b L := by
  rw [range_hull]
  ext i
  have h (j : Bool × Edge) : D (vertex b j) = score b L j := by
    change D.toLinearMap (vertex b j) = _
    rw [hD]; rfl
  have hv (j : Bool × Edge) := subset_convexHull ℝ _ (Set.mem_range_self (f := vertex b) j)
  constructor
  · intro hi j
    rw [← h,← h]
    exact hi.2 _ (hv _)
  intro hi
  refine ⟨hv i,?_⟩
  refine fun y hy => convexHull_min ?_ (convex_halfSpace_le D.toLinearMap.isLinear (D (vertex b i))) hy
  rintro _ ⟨j,rfl⟩
  change D (vertex b j) ≤ D (vertex b i)
  simpa only [← h] using hi j

def labelled (b : Bits n) : Set (Set (Bool × Edge)) :=
  {S | S = ∅ ∨ ∃ L, S = winners b L}

theorem labels_in (b : Bits n) {F : Set E} (hf : IsExposed ℝ (newton (law b)) F) :
    faceLabels b F ∈ labelled b := by
  rcases F.eq_empty_or_nonempty with rfl|hne
  · exact Or.inl rfl
  obtain ⟨D,rfl⟩ := hf hne
  obtain ⟨L,hL⟩ := heightScale_onto b D.toLinearMap
  exact Or.inr ⟨L,label_test b L D hL.symm⟩

def labelsEmbedding (b : Bits n) : Faces (newton (law b)) ↪o labelled b :=
  OrderEmbedding.ofMapLEIff
    (fun F => ⟨faceLabels b F.val,labels_in b F.property⟩)
    (fun F G => labels_order b F.property G.property)

theorem labels_onto (b : Bits n) : Function.Surjective (labelsEmbedding b) := by
  rintro ⟨S, hs⟩
  rcases hs with rfl|⟨L,rfl⟩
  · exact ⟨⟨∅,isExposed_empty⟩,rfl⟩
  let D : StrongDual ℝ E := LinearMap.toContinuousLinearMap (heightScale b L)
  exact ⟨⟨D.toExposed _,ContinuousLinearMap.toExposed.isExposed⟩,Subtype.ext (label_test b L D rfl)⟩

def labelsIso (b : Bits n) : Faces (newton (law b)) ≃o labelled b :=
  OrderIso.ofSurjective (labelsEmbedding b) (labels_onto b)

theorem labelled_eq (b : Bits n) {m : ℕ} (c : Bits m) : labelled b = labelled c := by
  simp only [labelled,winners_eq b c]

/-- An order isomorphism of the actual exposed faces, even across different word lengths. -/
def faceIso (b : Bits n) {m : ℕ} (c : Bits m) :
    Faces (newton (law b)) ≃o Faces (newton (law c)) :=
  (labelsIso b).trans ((Set.orderIsoOfEq _ _ (labelled_eq b c)).trans (labelsIso c).symm)

theorem face_lattice (b : Bits n) {m : ℕ} (c : Bits m) :
    Nonempty (Faces (body (W b)) ≃o Faces (body (W c))) ∧
    Nonempty (Faces (body (held b)) ≃o Faces (body (held c))) := by
  rw [body_held,body_held,body_W,body_W]
  exact ⟨⟨faceIso b c⟩,⟨faceIso b c⟩⟩

end MirrorPeriods.Walk


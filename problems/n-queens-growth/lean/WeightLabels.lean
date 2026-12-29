import KernelEstimate
import DummyEnergy

/-!
# Collecting the denominator weights at the diagonal labels

Each real edge has two distinct labels. Regroup the product by label to
obtain its entire load as an exponent. The same double-counting gives
the sum of the label loads, twice the mass on the real edges.
-/

namespace QueensGreedy
open QueensGeometry QueensOrient QueensChain QueensUpper QueensMass QueensPadding

variable {k : Nat} {c d : Int} {e : Cell}

def sumW (f : Density k) := total (edges k) f.w

def edgeLabels (c : Int) (e : Cell) := [first e, second c e]

theorem labels_nodup (hc : c=0 ∨ c=1) (he : e ∈ edges k) :
    (edgeLabels c e).Nodup := by
  have h := mem_edges.mp he
  unfold Valid at h
  simp [edgeLabels,first,second]
  omega

theorem labels_sub (hc : c=0 ∨ c=1) (he : e ∈ edges k) :
    ∀ d ∈ edgeLabels c e, d ∈ indices (2*k) := by
  have h := mem_edges.mp he
  unfold Valid at h
  intro d hd
  simp [edgeLabels,first,second] at hd
  exact mem_indices.mpr (by omega)

theorem labels_iff (he : e ∈ edges k) : d ∈ edgeLabels c e ↔ Label c e d := by
  have h := (mem_edges.mp he).2
  simp [edgeLabels,first,second,Label]
  omega

private theorem weight_hits (hc : c=0 ∨ c=1) (he : e ∈ edges k) (w : Nat) (d : Int) :
    hits (edgeLabels c e) d * w = if Label c e d then w else 0 := by
  by_cases h : Label c e d
  · rw [if_pos h,hits_eq (labels_nodup hc he) ((labels_iff he).mpr h),Nat.one_mul]
  rw [if_neg h,no_hit (fun hd => h ((labels_iff he).mp hd)),Nat.zero_mul]

theorem load_sum (hc : c=0 ∨ c=1) (f : Density k) :
    total (indices (2*k)) (load f c) = 2*sumW f := by
  unfold load
  rw [interchange,sumW,Nat.mul_comm 2 (total _ _),← total_mul]
  apply total_congr
  intro e he
  have l := total_hits_subset (nd_indices (2*k)) (labels_sub hc he)
  calc
    _ = total (indices (2*k)) (fun d => hits (edgeLabels c e) d * f.w e) :=
      total_congr (fun d _ => (weight_hits hc he _ d).symm)
    _ = _ := by rw [total_mul,l,Nat.mul_comm]; rfl

theorem denominator_product (hc : c=0 ∨ c=1) (f : Density k) (i : Nat) :
    mult (edges k) (fun e => den f c i e ^ f.w e) =
      mult (indices (2*k)) (fun d => residual f c i d ^ load f c d) := by
  let atLabel (d : Int) (e : Cell) := if Label c e d then f.w e else 0
  calc
    _ = mult (edges k) (fun e => mult (indices (2*k))
        (fun d => residual f c i d ^ atLabel d e)) := by
      apply mult_congr
      intro e he
      have h : den f c i e = mult (edgeLabels c e) (residual f c i) := by
        simp [den,edgeLabels]
      rw [h,letter_product _ (nd_indices _) _ _ (labels_sub hc he),← power_product]
      apply mult_congr
      intro d _
      rw [← Nat.pow_mul,weight_hits hc he]
    _ = mult (indices (2*k)) (fun d => mult (edges k)
        (fun e => residual f c i d ^ atLabel d e)) :=
      swap_product _ _ (fun e d => residual f c i d ^ atLabel d e)
    _ = _ := mult_congr (fun d _ => mult_power _ _ (atLabel d))

end QueensGreedy

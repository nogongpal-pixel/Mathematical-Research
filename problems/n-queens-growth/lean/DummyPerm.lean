import LabelMass
import UniformBase

/-! Under permutation of a complete matching, the indicator of one
particular dummy edge is independent of the exposure order. For a fixed
pairing it is exactly the indicator of the corresponding entry of the
permutation of unused labels. -/
namespace QueensPadding
open QueensChain QueensAMGM QueensMass QueensOrient QueensPerm

variable {k i : Nat} {c a d : Int} {ps : List Edge} {us : List Int}

theorem permute_marginal (hc : c=0 ∨ c=1) (k : Nat) (e : AugEdge) :
    marginal k c e =
    total (pairings k c) (fun ps => total (permute (unused k c ps))
      (fun us => fact (3*k) * hits (pad k ps us) e)) := by
  unfold marginal frequency ordered padded completions
  rw [total_flatMap,total_flatMap]
  apply total_congr
  intro ps hp
  rw [total_map]
  apply total_congr
  intro us hu
  have len := (mem_permute.mp hu).length_eq.trans (unused_length hc hp)
  rw [← pad_length hp len, ← length_permute, ← total_const]
  apply total_congr
  intro X hX
  exact sum_perm ((mem_permute.mp hX).map (fun x => indicator x e))

theorem index_at (hi : i < (indices k).length) : (indices k)[i] = (i:Int)+1 := by
  simp [indices]

theorem dummy_zip (len : us.length = 2*k) (hi : i < (indices k).length) :
    ((indices k)[i],d) ∈ (indices k).zip us ↔ nextAt i us = d := by
  have hu : i < us.length := by rw [len, ← indices_length]; exact hi
  rw [nextAt,List.getElem?_eq_getElem hu,Option.getD_some]
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zip, Prod.mk.injEq] at h
    have eq : j = i := by
      rw [index_at,index_at] at h
      omega
    subst j
    exact h.2
  · intro h
    have j : i < ((indices k).zip us).length := by rw [List.length_zip]; omega
    exact List.mem_iff_getElem.mpr ⟨i,j,by rw [List.getElem_zip,h]⟩

theorem dummy_at (hp : ps ∈ pairings k c) (len : us.length = 2*k)
    (hi : i < (indices k).length) (d : Int) :
    hits (pad k ps us) (.inr ((indices k)[i],d)) = indicator (nextAt i us) d := by
  have iff := (mem_pad_aux (ps:=ps)).trans (dummy_zip (d:=d) len hi)
  unfold indicator
  by_cases h : nextAt i us = d
  · rw [if_pos h, hits_eq (pad_nd hp len) (iff.mpr h)]
  · rw [if_neg h, no_hit (fun hx => h (iff.mp hx))]

theorem dummy_marginal_at (hc : c=0 ∨ c=1)
    (hi : i < (indices k).length) (d : Int) :
    marginal k c (.inr ((indices k)[i],d)) =
    total (pairings k c) (fun ps => total (permute (unused k c ps))
      (fun us => indicator (nextAt i us) d) * fact (3*k)) := by
  rw [permute_marginal hc]
  apply total_congr
  intro ps hp
  rw [← total_mul]
  apply total_congr
  intro us hu
  have len := (mem_permute.mp hu).length_eq.trans (unused_length hc hp)
  rw [dummy_at hp len hi, Nat.mul_comm]

theorem dummy_symm (hc : c=0 ∨ c=1) {b : Int}
    (ha : a ∈ indices k) (hb : b ∈ indices k) (d : Int) :
    marginal k c (.inr (a,d)) = marginal k c (.inr (b,d)) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
  rw [dummy_marginal_at hc hi, dummy_marginal_at hc hj]
  apply total_congr
  intro ps hp
  let U := unused k c ps
  have hu : U.length = (indices k).length :=
    (unused_length hc hp).trans (indices_length k).symm
  have nd := nd_permute (unused_nd k c ps)
  have len : ∀ X ∈ permute U, X.length = (indices k).length :=
    fun _ h => (mem_permute.mp h).length_eq.trans hu
  have perm : ∀ X ∈ permute U, ∀ Y, Y.Perm X → Y ∈ permute U :=
    fun _ hx _ h => mem_permute.mpr (h.trans (mem_permute.mp hx))
  have eq := (uniform_total nd len perm (fun x => indicator x d) i hi).trans
    (uniform_total nd len perm (fun x => indicator x d) j hj).symm
  have pos : 0 < (indices k).length := by omega
  have eq' := Nat.eq_of_mul_eq_mul_left pos eq
  exact congrArg (· * fact (3*k)) eq'

theorem dummy_real_mass (hc : c=0 ∨ c=1) (hd : d ∈ indices (2*k)) :
    2*k*marginal k c (.inr (1,d)) + realLoad k c d = (ordered k c).length := by
  have one : 1 ∈ indices k := by
    have h := mem_indices.mp hd
    apply mem_indices.mpr
    omega
  have h := label_split hc hd
  rw [total_congr (fun a ha => dummy_symm hc ha one d),total_const,indices_length] at h
  exact h

#print axioms dummy_real_mass
end QueensPadding

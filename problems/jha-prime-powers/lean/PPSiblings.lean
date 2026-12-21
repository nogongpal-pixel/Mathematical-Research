import PPOriginal
import PPCenterMoreUnit
import PPCanonical

namespace Four.Tower.PrimePower
open Four.Tower Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

private lemma length_eq (h5 : 5 < p) (r : ℕ) : 2*(p^r/2)+1=p^r := by
  have := Nat.odd_iff.mp ((hp.out.odd_of_ne_two (by omega)).pow (n:=r))
  omega

theorem nine_leading (h5 : 5 < p) (r : ℕ) :
    ∃ e : R p, Reduced p (normalized p r t9) (3+(p:R p)*e) := by
  have hn := length_eq h5 r
  have h := row_leading .IX h5 r 3 (by simpa only [entry,rightSide,hn] using Centre.center9_unit h5 r)
  simpa only [normalized,(finite_rows (p^r)).2.1,positive,entry,rightSide,hn] using h

theorem eight_leading (h5 : 5 < p) (r : ℕ) :
    ∃ e : R p, Reduced p (normalized p r t8) (13+(p:R p)*e) := by
  have hn := length_eq h5 r
  obtain ⟨a,ha⟩ := nine_leading h5 r
  have hm : p^r-1-p^r/2 = p^r/2 := by omega
  obtain ⟨b,hb⟩ := row_leading .VIII h5 r (4:R p)⁻¹
    (by simpa only [entry,leftSide,hn,hm] using Centre.center8_unit h5 r)
  have h4 : ¬p ∣ 4 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hu := (ZMod.isUnit_iff_coprime 4 (p^4)).mpr ((hp.out.coprime_iff_not_dvd.mpr h4).symm.pow_right 4)
  have hu' : IsUnit (4:R p) := by exact_mod_cast hu
  have hi := ZMod.mul_inv_of_unit _ hu'
  refine ⟨4*(a+b),?_⟩
  convert Reduced.four (Reduced.add hp.out ha hb) using 1
  · simp only [normalized,(finite_rows (p^r)).2.2,(finite_rows (p^r)).2.1,nonpos,
      entry,leftSide,hn,Finset.sum_range_reflect]
    ring
  · linear_combination -hi

theorem canonical_represents_all (j : Kind) (h5 : 5 < p) :
    Represents (factorialRow j) (canonicalRow p j) := by
  apply canonical_represents _ h5
  intro r _
  have hn := length_eq h5 r
  have hm : p^r-1-p^r/2 = p^r/2 := by omega
  cases j with
  | VII =>
    obtain ⟨e,he⟩ := Centre.center7_unit h5 r
    exact ⟨_,by simpa only [entry,half,rightSide,hn] using he⟩
  | IX =>
    obtain ⟨e,he⟩ := Centre.center9_unit h5 r
    exact ⟨_,by simpa only [entry,half,rightSide,hn] using he⟩
  | VIII =>
    obtain ⟨e,he⟩ := Centre.center8_unit h5 r
    exact ⟨_,by simpa only [entry,half,leftSide,hn,hm] using he⟩
end Four.Tower.PrimePower

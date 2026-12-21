import PPBaseCenter
import PPConcreteData
import PPOriginal

namespace Four.Tower.PrimePower
open Finset Centered
variable {p : ℕ} [hp : Fact p.Prime]

/-- Every negative offset in the first row has order at least three. -/
theorem negative_bulk_first (kind : Kind) (h5 : 5<p) :
    (p:R p)^3 ∣ ∑ i ∈ range (p/2+1), (canonicalRow p kind).neg 1 i := by
  apply dvd_sum
  intro i hi
  by_cases h0 : i = 0
  · subst i; simp only [(canonical_origin (p:=p) kind 1).2, dvd_zero]
  have hle := mem_range.mp hi
  have hf : i ≤ half p 1 := by simpa [half] using (Nat.le_of_lt_succ hle)
  have hn := canonical_length (p:=p) h5 1
  simp only [pow_one] at hn
  have hc := carry_bounds hp.out (r:=1) (s:=i) (by omega) (by simp only [pow_one]; omega)
  have h := (canonical_orders kind h5 (Nat.pos_of_ne_zero h0) hf).2
  have he : 3*(1-i.factorization p)-2*carries p i=3 := by omega
  rwa [he] at h

/-- A congruence for a normalized rational gives the corresponding higher
power congruence for the original sum. -/
theorem normalized_mod {q : ℚ} {r a k : ℕ} (hk : k≤4)
    (H : ∃ e : R p, Reduced p (q/(p:ℚ)^(2*r)) ((a:R p)+(p:R p)^k*e)) :
    Congruent p (2*r+k) q ((p:ℚ)^(2*r)*a) := by
  obtain ⟨e,n,d,hd,hq,he⟩ := H
  let f : R p →+* ZMod (p^k) := ZMod.castHom (Nat.pow_dvd_pow p hk) _
  have hh := congrArg f he
  have hz : (p:ZMod (p^k))^k=0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
  simp only [map_intCast,map_natCast,map_add,map_mul,map_pow,hz,zero_mul,add_zero] at hh
  have hcast : ((n-(a:ℤ)*d : ℤ):ZMod (p^k))=0 := by push_cast; rw [hh,sub_self]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hcast
  refine ⟨m,d,hd,?_⟩
  have h := congrArg (fun x:ℤ => (x:ℚ)) hm
  push_cast at h
  have hpq : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  field_simp at hq
  rw [pow_add]
  linear_combination hq + (p:ℚ)^(2*r)*h

theorem seven_value_square_of_positive (h5 : 5<p)
    (bulk : ∃ b : R p, ∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s =
      1+3*(p:R p)*logApprox p+(p:R p)^2*b) :
    ∃ u : R p, (canonicalRow p .VII).value 1 = 1+(p:R p)^2*u := by
  obtain ⟨a,ha⟩ := center7_base_modsq h5
  obtain ⟨b,hb⟩ := bulk
  obtain ⟨c,hc⟩ := negative_bulk_first .VII h5
  unfold Row.value
  simp only [half,pow_one, sum_add_distrib, ha,hb,hc]
  let x : R p := p
  let L := logApprox p
  refine ⟨a+b+x*c-9*L^2+3*x*L*(a-b-x*c)+x^2*a*(b+x*c),?_⟩
  dsimp only [x,L]
  ring

theorem seven_base_square_of_positive (h5 : 5<p)
    (bulk : ∃ b : R p, ∑ s ∈ range (p/2+1), (canonicalRow p .VII).pos 1 s =
      1+3*(p:R p)*logApprox p+(p:R p)^2*b) :
    Congruent p 4 (total t7 p) ((p:ℚ)^2) := by
  obtain ⟨u,hu⟩ := seven_value_square_of_positive h5 bulk
  have h := (factorial_represents .VII h5).sum hp.out h5 (r:=1) (by decide)
  rw [hu] at h
  rw [(finite_rows p).1]
  simp only [pow_one,Nat.mul_one] at h
  simpa using normalized_mod (p:=p) (r:=1) (k:=2) (a:=1) (q:=positive (V L₀) p)
    (by decide) ⟨u,by simpa [positive,factorialRow,rightSide] using h⟩

end Four.Tower.PrimePower

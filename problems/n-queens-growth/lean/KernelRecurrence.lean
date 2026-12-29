import SurvivalStep

/-! # One-step survival recurrence

On every ready prefix where e is free, compare the conditional
probability of avoiding every vertex of e to the ratio of consecutive
survival numerators. Bad prefixes contribute at most their full mass.
No independence of edge exposures is used.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain
open QueensGrowth (steps loss)

variable {k i G H : Nat} {c : Int} {f : Density k} {e : Cell} {p : List Cell}
  {δ : Nat → Nat}

theorem P_decreases (f : Density k) (c : Int) (i : Nat) (e : Cell) :
    P f c (i+1) e ≤ P f c i e := by
  have h : ∀ d, residual f c (i+1) d ≤ residual f c i d := by
    intro d
    have := Nat.mul_le_mul_right (load f c d) (show i ≤ i+1 by omega)
    unfold residual
    omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul (h _) (h _))

theorem P_pos (f : Density k) (c : Int) (hi : i < steps k) (e : Cell) :
    0 < P f c i e := by
  have h := Nat.lt_of_lt_of_le hi (show steps k ≤ k from Nat.sub_le _ _)
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (den_pos f c i e)

def Hazard (f : Density k) (c : Int) (G H : Nat) (δ : Nat → Nat) : Prop :=
  let L := law f c
  ∀ i < steps k, ∀ e ∈ edges k, ∀ p ∈ L.paths,
    ready f c G H i (p.take i) = true → freeAt c e (p.take i) = true →
    normal f c i (p.take i) * (P f c (i+1) e * L.mass) ≤
      safeScore f c i e (p.take i) * (P f c i e * L.mass) +
      normal f c i (p.take i) * (P f c i e * δ i)

private theorem balance {a b c s t u v : Nat} (pos : 0 < t)
    (h : t*a ≤ s*b + t*c) (g : s*u ≤ t*v) :
    u*a ≤ v*b + u*c := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (t*a)*u := by ac_rfl
    _ ≤ (s*b+t*c)*u := Nat.mul_le_mul_right _ h
    _ = s*u*b + t*(u*c) := by rw [Nat.add_mul]; ac_rfl
    _ ≤ t*v*b + t*(u*c) := Nat.add_le_add_right (Nat.mul_le_mul_right _ g) _
    _ = _ := by rw [Nat.mul_add,Nat.mul_assoc]

theorem survive_step (h : Hazard f c G H δ) (hi : i < steps k) (he : e ∈ edges k) :
    survive f c i e * P f c (i+1) e ≤
    (survive f c (i+1) e + δ i + badMass f c G H i) * P f c i e := by
  let L := law f c
  let a := P f c (i+1) e * L.mass
  let b := P f c i e * L.mass
  let t := P f c i e * δ i
  let bad := fun p => !ready f c G H i p
  have ab : a ≤ b := Nat.mul_le_mul_right _ (P_decreases f c i e)
  have av : total L.paths (fun p => portion L i (freeAt c e) p * a) ≤
      total L.paths (fun p => portion L (i+1) (freeAt c e) p * b +
        L.weight p * t + portion L i bad p * b) := by
    apply total_by_key (List.take i)
    intro p hp
    rw [fibre_mul,fibre_add,fibre_add,fibre_mul,fibre_mul,fibre_mul,
        fibre_portion,fibre_portion]
    by_cases op : freeAt c e (p.take i) = true
    · rw [if_pos op]
      by_cases go : ready f c G H i (p.take i) = true
      · have move : e ∈ boardMoves k c (stop f c) (p.take i) :=
          mem_boardMoves.mpr ⟨(ready_iff.mp go).1,he,by
            simpa [freeAt,List.all_eq_true] using op⟩
        have pos : 0 < normal f c i (p.take i) :=
          Nat.lt_of_lt_of_le (score_pos f c i e he) (term_le move _)
        have len : (p.take i).length = i := by
          have spec := board_spec k c (score f c) (stop f c) (score_pos f c)
          have bound : i ≤ p.length := by
            by_cases ht : p.length < i
            · rw [List.take_of_length_le (Nat.le_of_lt ht)] at move
              have st : boardMoves k c (stop f c) p = [] :=
                spec.stop p hp (Nat.lt_trans ht hi)
              rw [st] at move
              contradiction
            omega
          rw [List.length_take,Nat.min_eq_left bound]
        exact Nat.le_trans (balance pos (h i hi e he p hp go op) (safe_weight hp hi op len))
          (Nat.le_add_right _ _)
      · have hb : bad (p.take i) = true := by simp [bad,go]
        rw [if_pos hb]
        exact Nat.le_trans (Nat.mul_le_mul_left _ ab) (Nat.le_add_left _ _)
    · rw [if_neg op,Nat.zero_mul]
      exact Nat.zero_le _
  rw [total_mul,total_add,total_add,total_mul,total_mul,total_mul] at av
  change survive f c i e * a ≤ survive f c (i+1) e * b + L.mass * t +
    badMass f c G H i * b at av
  have pos : 0 < L.mass := (board_spec k c _ _ (score_pos f c)).mass
  apply Nat.le_of_mul_le_mul_right _ pos
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans av (Nat.le_of_eq ?_))
  · unfold a; ac_rfl
  · unfold b t
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    ac_rfl

#print axioms survive_step
end QueensGreedy

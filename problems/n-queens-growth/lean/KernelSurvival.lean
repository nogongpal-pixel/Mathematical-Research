import KernelRecurrence

/-! # Accumulation of survival errors

The predicted survival masses P are nonincreasing. Hence successive
absolute errors add, without exponential amplification. Error units
are unnormalized path weights. The final bound uses only a lower
survival estimate, since only marginal deficits enter the entropy loss.
-/
namespace QueensGreedy
open QueensGeometry QueensOrient QueensWalk QueensChain
open QueensGrowth (steps loss)

variable {k i G H E : Nat} {c : Int} {f : Density k} {e : Cell} {δ : Nat → Nat}

def accumulated (f : Density k) (c : Int) (G H : Nat) (δ : Nat → Nat) (i : Nat) :=
  total (List.range i) (fun j => δ j + badMass f c G H j)

theorem accumulated_succ (f : Density k) (c : Int) (G H : Nat) (δ : Nat → Nat) (i : Nat) :
    accumulated f c G H δ (i+1) = accumulated f c G H δ i + (δ i + badMass f c G H i) := by
  simp only [accumulated,total,List.range_succ,List.map_append,QueensAMGM.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

private theorem accumulate {M u v s t a b C : Nat} (pos : 0 < u) (dec : v ≤ u)
    (prev : M*u ≤ (s+a)*C) (step : s*v ≤ (t+b)*u) :
    M*v ≤ (t+(a+b))*C := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (M*u)*v := by ac_rfl
    _ ≤ ((s+a)*C)*v := Nat.mul_le_mul_right _ prev
    _ = (s*v + a*v)*C := by rw [← Nat.add_mul]; ac_rfl
    _ ≤ ((t+b)*u + a*u)*C :=
      Nat.mul_le_mul_right _ (Nat.add_le_add step (Nat.mul_le_mul_left _ dec))
    _ = _ := by rw [← Nat.add_mul]; ac_rfl

theorem survival_lower (h : Hazard f c G H δ) (hi : i ≤ steps k)
    (he : e ∈ edges k) :
    (law f c).mass * P f c i e ≤
      (survive f c i e + accumulated f c G H δ i) * coefficient f := by
  induction i with
  | zero =>
    have h0 : survive f c 0 e = (law f c).mass := by
      simp [survive,acceptedMass,freeAt,Law.mass]
    have eq : 0 < k := by
      have h := (mem_edges.mp he).1
      unfold Valid at h
      omega
    have val : P f c 0 e = coefficient f := by
      have pos := Nat.mul_pos eq f.pos
      simp [P,coefficient,den,residual,Nat.max_eq_right (show 1 ≤ k*f.D from pos),Nat.pow_two]
    rw [h0,val,show accumulated f c G H δ 0 = 0 by rfl,Nat.add_zero]
    exact Nat.le_refl _
  | succ i ih =>
    rw [accumulated_succ]
    have step := survive_step h hi he
    rw [Nat.add_assoc] at step
    exact accumulate (P_pos f c hi e) (P_decreases f c i e)
      (ih (Nat.le_of_succ_le hi)) step

theorem survive_split (he : e ∈ edges k) (c : Int) (f : Density k) (G H i : Nat) :
    survive f c i e ≤ usableMass f c G H i e + badMass f c G H i := by
  unfold survive usableMass badMass acceptedMass
  rw [← total_add]
  apply total_le
  intro p _
  by_cases op : freeAt c e (p.take i) = true
  · rw [if_pos op]
    by_cases go : ready f c G H i (p.take i) = true
    · have move : e ∈ boardMoves k c (stop f c) (p.take i) :=
        mem_boardMoves.mpr ⟨(ready_iff.mp go).1,he,by simpa [freeAt,List.all_eq_true] using op⟩
      rw [if_pos (usable_iff.mpr ⟨go,move⟩)]
      exact Nat.le_add_right _ _
    · simp [go]
  · rw [if_neg op]
    exact Nat.zero_le _

/-- The local comparison and explicit error allowances sufficient for
the deterministic marginal target. No global marginal estimate is an
input. The last bad mass charges the current step's discarded paths. -/
structure SurvivalBound (f : Density k) (c : Int) (G H E : Nat) (δ : Nat → Nat) : Prop where
  pos : 0 < G
  budget : steps k * total (edges k) f.w * E ≤ loss k * (law f c).mass * (k*f.D)
  hazard : Hazard f c G H δ
  tolerance : ∀ i < steps k, ∀ e ∈ edges k,
    G * ((law f c).mass-E) * P f c i e +
      H * coefficient f * (accumulated f c G H δ i + badMass f c G H i) ≤
    H * ((law f c).mass * P f c i e)

theorem availability_of_survival (h : SurvivalBound f c G H E δ) :
    AvailabilityBound f c G H E := by
  refine ⟨h.pos,h.budget,?_⟩
  intro i hi e he
  have s := survival_lower h.hazard (Nat.le_of_lt hi) he
  have t := Nat.le_trans s (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (survive_split he c f G H i) _))
  have u := Nat.le_trans (h.tolerance i hi e he) (Nat.mul_le_mul_left H t)
  have eq (x y z : Nat) : H * ((x+y+z) * coefficient f) =
      H * coefficient f * x + H * coefficient f * (z+y) := by
    rw [← Nat.mul_add]
    ac_rfl
  rw [eq] at u
  exact Nat.le_of_add_le_add_right u

theorem accuracy_of_survival (h : SurvivalBound f c G H E δ) : Accuracy f c :=
  accuracy_of_availability (availability_of_survival h)

#print axioms survival_lower
#print axioms accuracy_of_survival
end QueensGreedy

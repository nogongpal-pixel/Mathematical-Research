import GridMix
import GridJensen
import Tilt

/-!
# Stability of strict entropy tests under rational mixing

Apply the integer Jensen inequality independently on the cells and the
two diagonal slack vectors. The factors from common denominators cancel
exactly. A strict inequality then absorbs the fixed cost of adding a
second matrix by choosing a sufficiently large integer weight.
-/
namespace QueensGrid
open QueensGeometry QueensChain QueensUpper QueensMass

variable {n D F t b x y : Nat} {X Y : Matrix}

private theorem mix_entry (F D t u v : Nat) :
    (F*t*u + D*v)^(F*t*u+D*v) ≤
      (t+1)^(F*t*u+D*v) * ((F^u * u^u)^(F*t) * (D^v * v^v)^D) := by
  have eq (f w : Nat) : (f*w)^(f*w) = (f^w * w^w)^f := by
    rw [← Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm w f]
  have h := blend t 1 (F*u) (D*v)
  rw [Nat.one_mul,show t*(F*u)=F*t*u by ac_rfl, Nat.pow_one,
    eq F u,eq D v,← Nat.pow_mul] at h
  exact h

private theorem mix_part {α : Type} {l : List α} {u v w : α → Nat}
    (hu : total l u = n*D) (hv : total l v = n*F)
    (hw : total l w = n*(F*t*D+D*F)) (eq : ∀ i ∈ l, w i = F*t*u i + D*v i) :
    mult l (fun i => w i ^ w i) ≤ (t+1)^(n*(F*t*D+D*F)) *
      ((F^(n*D) * mult l (fun i => u i ^ u i))^(F*t) *
      (D^(n*F) * mult l (fun i => v i ^ v i))^D) := by
  rw [← hu,← hv,← hw,← mult_power,← mult_power,← mult_power,← mult_mul,← mult_mul,
    ← power_product,← power_product,← mult_mul,← mult_mul]
  apply mult_mono
  intro i hi
  rw [eq i hi]
  exact mix_entry _ _ _ _ _

private theorem triple (a n D : Nat) :
    a^(3*n*D) = a^(n*D) * (a^(n*D) * a^(n*D)) := by
  rw [← Nat.pow_add,← Nat.pow_add,Nat.mul_assoc]; congr 1; omega

private theorem mix_product {g p q i j k u v w : Nat}
    (cells : g ≤ (t+1)^(n*(F*t*D+D*F)) * ((F^(n*D) * i)^(F*t) * (D^(n*F) * u)^D))
    (plus : p ≤ (t+1)^(n*(F*t*D+D*F)) * ((F^(n*D) * j)^(F*t) * (D^(n*F) * v)^D))
    (minus : q ≤ (t+1)^(n*(F*t*D+D*F)) * ((F^(n*D) * k)^(F*t) * (D^(n*F) * w)^D)) :
    g * (p*q) ≤ (t+1)^(3*n*(F*t*D+D*F)) *
      ((F^(3*n*D) * (i * (j*k)))^(F*t) * (D^(3*n*F) * (u * (v*w)))^D) := by
  refine Nat.le_trans (Nat.mul_le_mul cells (Nat.mul_le_mul plus minus)) (Nat.le_of_eq ?_)
  rw [triple,triple,triple]
  simp only [Nat.mul_pow]
  ac_rfl

/-- Any fixed multiplier is overcome by a positive strict power gap. -/
private theorem exceed {P Q : Nat} (lt : P < Q) (C : Nat) : ∃ t, C * P^t < Q^t := by
  by_cases z : P = 0
  · subst P
    exact ⟨1,by simpa using lt⟩
  let t := C * P
  refine ⟨t,Nat.lt_of_mul_lt_mul_left (a:=P) ?_⟩
  calc
    _ = t * P^t := by unfold t; ac_rfl
    _ < (P+t)*P^t := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    _ ≤ P * (P+1)^t := QueensAzuma.power_lower _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lt _)

private theorem gap_times {p q a d : Nat} (lt : p < q) (hf : 0 < F) (hd : 0 < d)
    (D : Nat) : ∃ t, p^(F*t) * a^D < q^(F*t) * d^D := by
  obtain ⟨t,good⟩ := exceed (Nat.pow_lt_pow_left lt (Nat.ne_of_gt hf)) (a^D)
  refine ⟨t,?_⟩
  rw [Nat.pow_mul p,Nat.pow_mul q,Nat.mul_comm _ (a^D)]
  exact Nat.lt_of_lt_of_le good (Nat.le_mul_of_pos_right _ (Nat.pow_pos hd))

private theorem split_pow (a n F D t : Nat) :
    a^(n*(F*t*D+D*F)) = (a^(n*D))^(F*t) * (a^(n*F))^D := by
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,Nat.mul_add]
  congr 1
  ac_rfl

private theorem denominator (n F D t : Nat) :
    (F*t*D+D*F)^(3*n*(F*t*D+D*F)) =
    (t+1)^(3*n*(F*t*D+D*F)) * ((F^(3*n*D))^(F*t) * (D^(3*n*F))^D) *
      ((D^(3*n*D))^(F*t) * (F^(3*n*F))^D) := by
  have eq : F*t*D+D*F = (t+1)*(F*D) := by rw [Nat.succ_mul]; ac_rfl
  calc
    _ = ((t+1)*(F*D))^(3*n*(F*t*D+D*F)) := congrArg (· ^ (3*n*(F*t*D+D*F))) eq
    _ = _ := by
      rw [Nat.mul_pow (t+1),split_pow (F*D)]
      simp only [Nat.mul_pow]
      ac_rfl

private theorem keep_gap {g i u a d : Nat}
    (hd : 0 < D) (hf : 0 < F)
    (bound : g ≤ (t+1)^(3*n*(F*t*D+D*F)) *
      ((F^(3*n*D) * i)^(F*t) * (D^(3*n*F) * u)^D))
    (lt : (i * a^(n*D))^(F*t) * (u * a^(n*F))^D <
      (D^(3*n*D) * d^(n*D))^(F*t) * (F^(3*n*F) * d^(n*F))^D) :
    g * a^(n*(F*t*D+D*F)) < (F*t*D+D*F)^(3*n*(F*t*D+D*F)) * d^(n*(F*t*D+D*F)) := by
  let H := (t+1)^(3*n*(F*t*D+D*F)) * ((F^(3*n*D))^(F*t) * (D^(3*n*F))^D)
  have hp : 0 < H := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _))
    (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hf)) (Nat.pow_pos (Nat.pow_pos hd)))
  rw [denominator,split_pow a,split_pow d]
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ bound) ?_
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt hp) (Nat.le_of_eq ?_)) <;>
    simp only [H,Nat.mul_pow] <;> ac_rfl

theorem mix_moment (hX : Admissible n D X) (hY : Admissible n F Y) (t : Nat) :
    batch n (F*t*D+D*F) (mix n (F*t) D X Y) ≤ (t+1)^(3*n*(F*t*D+D*F)) *
      ((F^(3*n*D) * batch n D X)^(F*t) * (D^(3*n*F) * batch n F Y)^D) := by
  have hz := mix_ok hX hY (F*t) D
  unfold batch
  refine mix_product ?_ ?_ ?_
  · rw [cell_full hz,cell_full hX,cell_full hY]
    exact mix_part (full_sum hX) (full_sum hY) (full_sum hz)
      (fun _ hp => mix_point hX hY (F*t) D hp)
  · exact mix_part (band_mass hX (.inl rfl)) (band_mass hY (.inl rfl))
      (band_mass hz (.inl rfl)) (fun j _ => mix_rem hX hY (F*t) D (.inl rfl) j)
  · exact mix_part (band_mass hX (.inr rfl)) (band_mass hY (.inr rfl))
      (band_mass hz (.inr rfl)) (fun j _ => mix_rem hX hY (F*t) D (.inr rfl) j)

theorem mix_rich (hX : Admissible n D X) (hY : Admissible n F Y)
    (h : RichGrid n D X x y b) (hd : 0 < D) (hf : 0 < F) (hb : 0 < b) (hy : 0 < y) :
    ∃ t, RichGrid n (F*t*D+D*F) (mix n (F*t) D X Y) x y b := by
  unfold RichGrid at *
  rw [← Nat.mul_assoc 3 n D] at h
  have good : 0 < F^(3*n*F) * ((b^(b+1))^3 * y)^(n*F) :=
    Nat.mul_pos (Nat.pow_pos hf)
      (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos hb)) hy))
  obtain ⟨t,lt⟩ := gap_times
    (a:=batch n F Y * ((((b+1)^(b+1))^3 * (x*n))^(n*F))) h hf good D
  refine ⟨t,?_⟩
  rw [← Nat.mul_assoc 3 n]
  exact keep_gap hd hf (mix_moment hX hY t) lt

#print axioms mix_moment
#print axioms mix_rich
end QueensGrid

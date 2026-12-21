import QProof.Rectangles
import Mathlib.Tactic.Ring

/-!
Dousse--Kim Conjecture 7.2, widths five and six.

The signed first difference D is a sum of four terms in the strip
around the peak (lemma d3). The unrestricted coefficients U and their
partial sums C have exact formulas after rescaling by 8100. These are
proved by the recurrence, with no assumption about their period.
For n ≥ 16 the sign follows from polynomial estimates, while earlier
values are checked by kernel reduction of these same closed forms.
A change of sign propagates from the strip by the recurrence for D.
-/

namespace DK72.Six

def f (m n : ℕ) (t : ℤ) : ℤ := if t < 0 then 0 else F m n t.toNat
def U (m : ℕ) (t : ℤ) : ℤ := f m t.toNat t
def D (m n : ℕ) (t : ℤ) := f m n t - f m n (t-1)
def A (m : ℕ) (t : ℤ) := U m t - U m (t-1)

lemma f_neg (m n : ℕ) {t : ℤ} (ht : t < 0) : f m n t = 0 := if_pos ht

lemma u_neg (m : ℕ) {t : ℤ} (ht : t < 0) : U m t = 0 := if_pos ht

lemma step (m n : ℕ) (t : ℤ) :
    f (m+1) (n+1) t = f (m+1) n t + f m (n+1) (t-(n+1)) + f m n (t-(n+1)) := by
  by_cases hit : t < 0
  · simp [f_neg _ _ hit, f_neg _ _ (show t-(n+1)<0 by omega)]
  simp only [f, if_neg hit, F.eq_3, show (t-(n+1)).toNat=t.toNat-(n+1) by omega]
  split_ifs <;> omega

lemma stable (m n : ℕ) (t : ℤ) (ht : t ≤ n) : f m n t = U m t := by
  have hn : t.toNat ≤ n := by omega
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    cases m with
    | zero => simp [f, U, F]
    | succ m =>
      simp only [step, f_neg _ _ (show t-(n+1)<0 by omega), add_zero, ih (by omega)]

lemma sym (m n : ℕ) (t : ℤ) : f m n t = f n m t := by rw [f, f, F_symm]

lemma ustep (m : ℕ) (t : ℤ) :
    U (m+1) t = U m t + U (m+1) (t-(m+1)) + U m (t-(m+1)) := by
  rw [← stable (m+1) (t.toNat+1) t (by omega), sym, step]
  rw [sym _ m, sym t.toNat (m+1), sym t.toNat m, stable _ _ _ (by omega),
    stable _ _ _ (by omega), stable _ _ _ (by omega)]

lemma dstep (m n : ℕ) (t : ℤ) :
    D (m+1) (n+1) t = D (m+1) n t +
      D m (n+1) (t-(n+1)) + D m n (t-(n+1)) := by
  simp only [D, step, show t-1-(n+1)=t-(n+1)-1 by omega]
  omega

def C (m : ℕ) (t : ℤ) : ℤ := if t<0 then 0 else U m t + C m (t-1)
termination_by (t+1).toNat
decreasing_by omega

def H (t : ℤ) : ℤ := if t=0 then 1 else if t=1 then 3 else 0

lemma c_neg (m : ℕ) {t : ℤ} (ht : t<0) : C m t = 0 := by rw [C, if_pos ht]

lemma cstep (m : ℕ) (t : ℤ) : C m t = U m t + C m (t-1) := by
  by_cases ht : t<0
  · simp [c_neg m ht, u_neg m ht, c_neg m (show t-1 < 0 by omega)]
  exact (C.eq_1 m t).trans (if_neg ht)

lemma d0 (m n : ℕ) (t : ℤ) (ht : t≤n) : D m n t=A m t := by
  rw [D, A, stable _ _ _ ht, stable _ _ _ (by omega)]

lemma d1 (m n : ℕ) (t : ℤ) (ht : t<2*(n+1:ℤ)) :
    D (m+1) n t = A (m+1) t - 2*U m (t-(n+1)) :=
  if h : t ≤ n then
    by rw [d0 _ _ _ h, u_neg _ (show t-(n+1)<0 by omega), mul_zero, sub_zero]
  else
    have next := d1 m (n+1) t (by omega)
    have recEq := dstep m n t
    by rw [d0 m _ _ (by omega), d0 m _ _ (by omega), A] at recEq
       rw [show t-(↑(n+1:ℕ)+1)=t-(n+1)-1 by omega] at next
       omega
termination_by (t-n).toNat
decreasing_by omega

lemma c2 (m : ℕ) (t : ℤ) : C m t = U m t + U m (t-1) + C m (t-2) := by
  rw [cstep, cstep m (t-1), show t-1-1=t-2 by omega, add_assoc]

lemma d2 (m n : ℕ) (t : ℤ) (ht : t<3*(n+1:ℤ)) :
    D (m+2) n t = A (m+2) t - 2*U (m+1) (t-(n+1)) + 2*C m (t-2*(n+1)) :=
  if h : t ≤ n then
    by rw [d1 _ _ _ (by omega), c_neg _ (show t-2*(n+1)<0 by omega), mul_zero, add_zero]
  else
    have next := d2 m (n+1) t (by omega)
    have recEq := dstep (m+1) n t
    by rw [d1 m _ _ (by omega), d1 m _ _ (by omega), A] at recEq
       rw [show t-(n+1)-(↑(n+1:ℕ)+1)=t-2*(n+1)-1 by omega,
        show t-(n+1)-(n+1)=t-2*(n+1) by omega] at recEq
       rw [show t-(↑(n+1:ℕ)+1)=t-(n+1)-1 by omega,
         show t-2*(↑(n+1:ℕ)+1)=t-2*(n+1)-2 by omega] at next
       rw [c2]
       rw [show m+1+1=m+2 by omega] at recEq
       omega
termination_by (t-n).toNat
decreasing_by omega

lemma csmall (m : ℕ) (hm : m=2 ∨ m=3) (r : ℤ) (hr : r≤1) :
    C m r=H r := by
  by_cases hn : r<0
  · simp [H, show r ≠ 0 by omega, show r ≠ 1 by omega, c_neg m hn]
  have : r=0 ∨ r=1 := by omega
  have hz : C m 0 = 1 := by
    rw [cstep, c_neg _ (show (0:ℤ)-1<0 by omega)]
    cases m <;> simp [U, f, F]
  rcases this with rfl|rfl
  · exact hz.trans (by decide : 1=H 0)
  rw [cstep, show (1:ℤ)-1=0 by decide, hz]
  rcases hm with rfl|rfl <;> simp [U,f,F,H]

lemma d3 (m n : ℕ) (hm : m=2 ∨ m=3) (hn : 0<n) (t : ℤ) (ht : t≤3*(n+1:ℤ)+1) :
    D (m+3) n t = A (m+3) t - 2*U (m+2) (t-(n+1)) +
      2*C (m+1) (t-2*(n+1)) - 2*H (t-3*(n+1)) := by
  have next := d2 (m+1) (n+1) t (by omega)
  have recEq := dstep (m+2) n t
  rw [d2 m _ _ (by omega), d2 m _ _ (by omega), A] at recEq
  rw [show m+2+1=m+3 by omega, show t-(n+1)-(↑(n+1:ℕ)+1)=t-2*(n+1)-1 by omega,
    show t-(n+1)-(n+1)=t-2*(n+1) by omega, c_neg _ (show t-(n+1)-2*(↑(n+1:ℕ)+1)<0 by omega),
    show t-(n+1)-2*(n+1)=t-3*(n+1) by omega, csmall m hm _ (by omega)] at recEq
  rw [show m+1+2=m+3 by omega, show m+1+1=m+2 by omega,
    show t-(↑(n+1:ℕ)+1)=t-(n+1)-1 by omega,
    show t-2*(↑(n+1:ℕ)+1)=t-2*(n+1)-2 by omega] at next
  rw [c2]
  omega

/-- Closed forms for 8100 U_m(t), with errors of periods 3 and 5.
    U_m is the unrestricted generating function for largest part ≤ m. -/
def aa (t : ℤ) := if t%3=0 then 300 else (0:ℤ)
def ab (t : ℤ) := if t%5=0 then 540 else (0:ℤ)
def bb (t : ℤ) := if t%3=0 then 0 else if t%3=1 then 2 else (-2:ℤ)
def bc (t : ℤ) := if t%5=0 then 0 else if t%5=1 then 972 else
  if t%5=2 then 324 else if t%5=3 then -324 else (-972:ℤ)
def cc (t : ℤ) := if t%3=0 then 2 else if t%3=1 then 0 else (-2:ℤ)
def cd (t : ℤ) := if t%3=1 then 16 else (-8:ℤ)

def poly (m : ℕ) (t : ℤ) : ℤ :=
  match m with
  | 1 => 16200
  | 2 => 16200*t
  | 3 => 900*(6*t^2+12) + 18*aa t
  | 4 => 900*(t^3+15*t+bb t)
  | 5 => 6*(15*t^4+825*t^2+1860+aa t+ab t)
  | 6 => 2*(3*t^5+455*t^3+6270*t+t*aa t+200*bb t+bc t)
  | _ => 0

def W (m : ℕ) (t : ℤ) : ℤ := if t<0 then 0 else if t=0 then 8100 else poly m t

def S (m : ℕ) (t : ℤ) : ℤ :=
  if m=3 then 900*(2*t^3+3*t^2+15*t+7+cc t)
  else 75*(3*t^4+6*t^3+93*t^2+90*t+116+cd t)

def Y (m : ℕ) (t : ℤ) : ℤ := if t<0 then 0 else S m t

lemma recPoly (m : ℕ) (hm : m<6) (t : ℤ) :
    poly (m+1) t = poly m t + poly (m+1) (t-(m+1)) + poly m (t-(m+1)) := by
  have small : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [poly]
  all_goals ring_nf
  · simp [aa, show (-3+t)%3=t%3 by omega]
  · unfold aa bb
    split_ifs <;> omega
  · rw [show ab (-5+t)=ab t by simp [ab, show (-5+t)%5=t%5 by omega]]
    unfold aa bb
    split_ifs <;> omega
  · rw [show aa (-6+t)=aa t by simp [aa, show (-6+t)%3=t%3 by omega],
      show bb (-6+t)=bb t by simp [bb, show (-6+t)%3=t%3 by omega]]
    unfold ab bc
    split_ifs <;> omega

lemma recLow : ∀ m t : Fin 6, (t:ℕ) ≤ m.val →
    W (m.val+1) (t.val+1) = W m.val (t.val+1) + W (m.val+1) ((t.val+1)-(m.val+1)) +
      W m.val ((t.val+1)-(m.val+1)) := by decide +kernel

lemma recW (m : ℕ) (hm : m<6) (t : ℤ) (ht : 0<t) :
    W (m+1) t = W m t + W (m+1) (t-(m+1)) + W m (t-(m+1)) :=
  if gt : (m+1:ℤ)<t then by
    simpa only [W, if_neg (show ¬ t<0 by omega), if_neg (show ¬ t=0 by omega),
      if_neg (show ¬ t-(m+1)<0 by omega), if_neg (show ¬ t-(m+1)=0 by omega)]
      using recPoly m hm t
  else by
    have h := recLow ⟨m,hm⟩ ⟨(t-1).toNat,by omega⟩ (by simp; omega)
    simpa only [show ((t-1).toNat:ℤ)+1=t by omega] using h

lemma closedU (m : ℕ) (hm : m≤6) (t : ℤ) : 8100*U m t = W m t :=
  if hn : t<0 then by simp [u_neg _ hn,W,hn]
  else if hz : t=0 then by cases m <;> simp [hz,U,f,F,W]
  else
    match m with
    | 0 => by simp [U,f,F,W,hn,hz,poly, show t.toNat≠0 by omega]
    | m+1 =>
      have ih₁ := closedU m (by omega) t
      have ih₂ := closedU (m+1) hm (t-(m+1))
      have ih₃ := closedU m (by omega) (t-(m+1))
      by rw [ustep, recW _ (by omega) _ (by omega)]
         omega
termination_by m+t.toNat
decreasing_by all_goals omega

lemma recS (m : ℕ) (hm : m=3 ∨ m=4) (t : ℤ) :
    S m t = poly m t + S m (t-1) := by
  rcases hm with rfl|rfl <;> norm_num [S,poly] <;> ring_nf
  · unfold aa cc
    split_ifs <;> omega
  · unfold bb cd
    split_ifs <;> omega

lemma closedC (m : ℕ) (hm : m=3 ∨ m=4) (t : ℤ) : 8100*C m t = Y m t :=
  if hn : t<0 then by simp [c_neg _ hn,Y,hn]
  else if hz : t=0 then by
    rw [hz, cstep, c_neg _ (show (0:ℤ)-1<0 by omega), add_zero, closedU m (by omega)]
    rcases hm with rfl|rfl <;> decide +kernel
  else
    have ih := closedC m hm (t-1)
    by rw [cstep, mul_add, ih, closedU m (by omega), Y, Y, if_neg hn, recS _ hm t, if_neg (show ¬ t-1<0 by omega),
         W, if_neg hn, if_neg hz]
termination_by t.toNat
decreasing_by omega

def E (m : ℕ) (n t : ℤ) :=
  W (m+3) t - W (m+3) (t-1) - 2*W (m+2) (t-(n+1)) +
    2*Y (m+1) (t-2*(n+1)) - 2*8100*H (t-3*(n+1))

lemma scaled (m n : ℕ) (hm : m=2 ∨ m=3) (hn : 0<n) (t : ℤ) (ht : t≤3*(n+1:ℤ)+1) :
    8100*D (m+3) n t = E m n t := by
  rw [d3 m n hm hn t ht, A, E,
    ← closedU _ (show m+3 ≤ 6 by omega), ← closedU _ (show m+3 ≤ 6 by omega),
    ← closedU _ (show m+2 ≤ 6 by omega), ← closedC _ (show m+1=3 ∨ m+1=4 by omega)]
  ring

def P4 (t : ℤ) := 900*(t^3+15*t)
def P5 (t : ℤ) := 6*(15*t^4+825*t^2+2068)
def P6 (t : ℤ) := 2*(3*t^5+455*t^3+6370*t)
def J3 (t : ℤ) := 900*(2*t^3+3*t^2+15*t+7)
def J4 (t : ℤ) := 75*(3*t^4+6*t^3+93*t^2+90*t+116)

def M5 (n t : ℤ) := P5 t - P5 (t-1) - 2*P4 (t-(n+1)) + 2*J3 (t-2*(n+1))
def M6 (n t : ℤ) := P6 t - P6 (t-1) - 2*P5 (t-(n+1)) + 2*J4 (t-2*(n+1))

lemma p4 (t : ℤ) (ht : 0<t) : P4 t - 1800 ≤ W 4 t ∧ W 4 t ≤ P4 t + 1800 := by
  simp only [W, if_neg (show ¬t<0 by omega), if_neg ht.ne', poly, bb, P4]
  split_ifs <;> omega

lemma p5 (t : ℤ) (ht : 0<t) : P5 t - 4000 ≤ W 5 t ∧ W 5 t ≤ P5 t + 4000 := by
  simp only [W, if_neg (show ¬t<0 by omega), if_neg ht.ne', poly, aa, ab, P5]
  split_ifs <;> omega

lemma p6 (t : ℤ) (ht : 0<t) :
    P6 t - 400*t-2800 ≤ W 6 t ∧ W 6 t ≤ P6 t + 400*t+2800 := by
  have b1 : -2 ≤ bb t ∧ bb t ≤ 2 := by unfold bb; split_ifs <;> omega
  have b2 : -972 ≤ bc t ∧ bc t ≤ 972 := by unfold bc; split_ifs <;> omega
  simp only [W, if_neg (show ¬t<0 by omega), if_neg ht.ne', poly, aa, P6]
  split_ifs <;> omega

lemma j3 (t : ℤ) (ht : 0≤t) : J3 t - 1800 ≤ Y 3 t ∧ Y 3 t ≤ J3 t + 1800 := by
  simp only [Y, if_neg (show ¬t<0 by omega), S, if_true, cc, J3]
  split_ifs <;> omega

lemma j4 (t : ℤ) (ht : 0≤t) : J4 t - 1200 ≤ Y 4 t ∧ Y 4 t ≤ J4 t + 1200 := by
  simp only [Y, if_neg (show ¬t<0 by omega), S, if_neg (show ¬ (4:ℕ)=3 by decide), cd, J4]
  split_ifs <;> omega

lemma hbound (t : ℤ) : 0 ≤ H t ∧ H t ≤ 3 := by unfold H; split_ifs <;> omega

lemma bound5 (n t : ℤ) (hn : 0<n) (ht : 2*n+2≤t) :
    M5 n t - 70000 ≤ E 2 n t ∧ E 2 n t ≤ M5 n t + 70000 := by
  have h₁ := p5 t (by omega)
  have h₂ := p5 (t-1) (by omega)
  have h₃ := p4 (t-(n+1)) (by omega)
  have h₄ := j3 (t-2*(n+1)) (by omega)
  have h₅ := hbound (t-3*(n+1))
  simp only [M5, E, Nat.reduceAdd]
  omega

lemma bound6 (n t : ℤ) (hn : 0<n) (ht : 2*n+2≤t) (ht' : t≤3*n+4) :
    M6 n t - (70000+2400*n) ≤ E 3 n t ∧ E 3 n t ≤ M6 n t + (70000+2400*n) := by
  have h₁ := p6 t (by omega)
  have h₂ := p6 (t-1) (by omega)
  have h₃ := p5 (t-(n+1)) (by omega)
  have h₄ := j4 (t-2*(n+1)) (by omega)
  have h₅ := hbound (t-3*(n+1))
  simp only [M6, E, Nat.reduceAdd]
  omega

lemma six (k : ℕ) (hk : k<6) : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega

set_option maxHeartbeats 2500000 in
lemma bigEven (x : ℤ) (hx : 0 ≤ x) (k : ℕ) (hk : k<6) :
    let v := M5 (2*(8+x)) (5*(8+x)-1+k)
    if k≤2 then 70000 ≤ v else v ≤ -70000 := by
  have h2 : 0 ≤ x^2 := sq_nonneg _
  rcases six k hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [M5,P5,P4,J3] <;> ring_nf
  all_goals omega

set_option maxHeartbeats 2500000 in
lemma bigOdd (x : ℤ) (hx : 0 ≤ x) (k : ℕ) (hk : k<6) :
    let v := M5 (2*(8+x)+1) (5*(8+x)+2+k)
    if k≤2 then 70000 ≤ v else v ≤ -70000 := by
  have h2 : 0 ≤ x^2 := sq_nonneg _
  rcases six k hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [M5,P5,P4,J3] <;> ring_nf
  all_goals omega

set_option maxHeartbeats 2500000 in
lemma bigSix (x : ℤ) (hx : 0 ≤ x) (k : ℕ) (hk : k<6) :
    let v := M6 (16+x) (3*(16+x)-1+k)
    if k≤2 then (70000+2400*(16+x)) ≤ v else v ≤ -(70000+2400*(16+x)) := by
  have h2 : 0 ≤ x^2 := sq_nonneg _
  have h3 : 0 ≤ x^3 := pow_nonneg hx _
  rcases six k hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [M6,P6,P5,J4] <;> ring_nf
  all_goals omega

def peak5 (n : ℕ) := (5*n+3)/2
def peak6 (n : ℕ) := 3*n+1

def bandVal (m : ℕ) (p : ℕ → ℕ) (n k : ℕ) : ℤ :=
  E m n ((p n : ℤ) - 2 + k)

def band (m : ℕ) (p : ℕ → ℕ) : Prop := ∀ n k : ℕ, 0<n → k<6 →
  if k≤2 then 0 ≤ bandVal m p n k else bandVal m p n k ≤ 0

set_option maxHeartbeats 2500000 in
lemma early5 : ∀ n : Fin 15, ∀ k : Fin 6, if k.val ≤ 2 then
    0 ≤ bandVal 2 peak5 (n.val+1) k.val else bandVal 2 peak5 (n.val+1) k.val ≤ 0 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
lemma early6 : ∀ n : Fin 15, ∀ k : Fin 6, if k.val ≤ 2 then
    0 ≤ bandVal 3 peak6 (n.val+1) k.val else bandVal 3 peak6 (n.val+1) k.val ≤ 0 := by
  decide +kernel

lemma center5 (n k : ℕ) (hn : 16≤n) (hk : k<6) :
    let v := M5 n ((peak5 n : ℤ)-2+k)
    if k≤2 then 70000 ≤ v else v ≤ -70000 := by
  let x : ℤ := (n:ℤ)/2 - 8
  have hx : 0≤x := by unfold x; omega
  unfold peak5
  by_cases he : n%2=0
  · have h1 : (n:ℤ) = 2*(8+x) := by unfold x; omega
    have h2 : (((5*n+3)/2:ℕ):ℤ)-2+k = 5*(8+x)-1+k := by unfold x; omega
    rw [h1,h2]
    exact bigEven x hx k hk
  have h1 : (n:ℤ) = 2*(8+x)+1 := by unfold x; omega
  have h2 : (((5*n+3)/2:ℕ):ℤ)-2+k = 5*(8+x)+2+k := by unfold x; omega
  rw [h1,h2]
  exact bigOdd x hx k hk

lemma band5 : band 2 peak5 := by
  intro n k hn hk
  by_cases hs : n<16
  · have h := early5 ⟨n-1,by omega⟩ ⟨k,hk⟩
    simpa only [Nat.sub_add_cancel hn] using h
  let t := (peak5 n : ℤ)-2+k
  have hb := bound5 n t (by omega) (by unfold t peak5; omega)
  have hm := center5 n k (by omega) hk
  unfold bandVal
  dsimp only [t] at hm hb
  split_ifs at * <;> omega

lemma center6 (n k : ℕ) (hn : 16≤n) (hk : k<6) :
    let v := M6 n ((peak6 n : ℤ)-2+k)
    if k≤2 then 70000+2400*(n:ℤ) ≤ v else v ≤ -(70000+2400*(n:ℤ)) := by
  let x : ℤ := (n:ℤ)-16
  have hx : 0≤x := by unfold x; omega
  have h1 : (n:ℤ) = 16+x := by unfold x; omega
  have h2 : (peak6 n : ℤ)-2+k = 3*(16+x)-1+k := by unfold x peak6; omega
  rw [h1,h2]
  exact bigSix x hx k hk

lemma band6 : band 3 peak6 := by
  intro n k hn hk
  by_cases hs : n<16
  · have h := early6 ⟨n-1,by omega⟩ ⟨k,hk⟩
    simpa only [Nat.sub_add_cancel hn] using h
  let t := (peak6 n : ℤ)-2+k
  have hb := bound6 n t (by omega) (by unfold t peak6; omega) (by unfold t peak6; omega)
  have hm := center6 n k (by omega) hk
  unfold bandVal
  dsimp only [t] at hm hb
  split_ifs at * <;> omega

def AtPeak (m : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ n, 0<n → ∀ t : ℤ, (t ≤ p n → 0 ≤ D m n t) ∧ ((p n:ℤ)<t → D m n t ≤ 0)

lemma central {m : ℕ} {p : ℕ → ℕ} (hm : m=2 ∨ m=3) (hb : band m p)
    (hp : ∀ n, p n ≤ 3*n+1) (n : ℕ) (hn : 0<n) (t : ℤ)
    (ht : (p n:ℤ)-2 ≤ t) (ht' : t ≤ (p n:ℤ)+3) :
    (t ≤ p n → 0 ≤ D (m+3) n t) ∧ ((p n:ℤ)<t → D (m+3) n t ≤ 0) := by
  let k := (t-(p n:ℤ)+2).toNat
  have hk : k<6 := by unfold k; omega
  have htk : (p n:ℤ)-2+k=t := by unfold k; omega
  have h := hb n k hn hk
  have eq := scaled m n hm hn t (by have := hp n; omega)
  unfold bandVal at h
  rw [htk] at h
  split_ifs at * <;> omega

lemma oneColumn (m p : ℕ) (hp : 1≤p) (hm : p≤m) (t : ℤ) :
    (t ≤ p → 0 ≤ D m 1 t) ∧ ((p:ℤ)<t → D m 1 t ≤ 0) := by
  simp only [D, f, F_symm m 1, F_one, f1]
  split_ifs at * <;> omega

/-- The increment at n+1 is a sum of the two neighboring width-(m+2)
    differences, shifted right by n+1. -/
structure Profile (m : ℕ) (p l : ℕ → ℕ) : Prop where
  width : m=2 ∨ m=3
  low : AtPeak (m+2) l
  mid : band m p
  top : ∀ n, p n ≤ 3*n+1
  one : 1≤p 1 ∧ p 1≤m+3
  lower : ∀ n, n ≤ p n
  step : ∀ n, p (n+1) ≤ p n+3
  step' : ∀ n, p (n+1) ≤ l n+(n+1)+3
  mono : ∀ n, l n ≤ l (n+1)

namespace Profile

variable {m : ℕ} {p l : ℕ → ℕ} (b : Profile m p l)

include b in
lemma left (n : ℕ) (hn : 0<n) (t : ℤ) (ht : t≤p n) :
    0 ≤ D (m+3) n t :=
  if h : n=1 then by subst n; exact (oneColumn _ _ b.one.1 b.one.2 t).1 ht
  else if hc : (p n:ℤ)-2 ≤ t then
    (central b.width b.mid b.top n hn t hc (by omega)).1 ht
  else
    have hs : 0<n-1 := by omega
    have hp := b.step (n-1)
    have hi := b.step' (n-1)
    have hm := b.mono (n-1)
    have eq := dstep (m+2) (n-1) t
    by rw [Nat.sub_add_cancel hn] at hp hi hm eq
       have lh := left (n-1) hs t (by omega)
       have le := (b.low n hn (t-((n-1:ℕ)+1:ℤ))).1 (by omega)
       have le' := (b.low _ hs (t-((n-1:ℕ)+1:ℤ))).1 (by omega)
       rw [show m+2+1=m+3 by omega] at eq
       omega
termination_by n
decreasing_by omega

include b in
lemma far (hl : p 1 ≤ 1+l 1) (n : ℕ) (hn : 0<n) (t : ℤ)
    (ht : n+l n<t) : D (m+3) n t ≤ 0 :=
  if h : n=1 then by
    subst n
    exact (oneColumn _ _ b.one.1 b.one.2 t).2 (by omega)
  else
    have hs : 0<n-1 := by omega
    have hm := b.mono (n-1)
    have eq := dstep (m+2) (n-1) t
    by rw [Nat.sub_add_cancel hn] at hm eq
       have rh := far hl (n-1) hs t (by omega)
       have le := (b.low n hn (t-((n-1:ℕ)+1:ℤ))).2 (by omega)
       have le' := (b.low _ hs (t-((n-1:ℕ)+1:ℤ))).2 (by omega)
       rw [show m+2+1=m+3 by omega] at eq
       omega
termination_by n
decreasing_by omega

include b in
lemma right (hl : p 1 ≤ 1+l 1) (n : ℕ) (hn : 0<n) (t : ℤ)
    (ht : (p n:ℤ)<t) : D (m+3) n t ≤ 0 :=
  if hc : t ≤ (p n:ℤ)+3 then
    (central b.width b.mid b.top n hn t (by omega) hc).2 ht
  else if h : n+l n<t then b.far hl n hn t h
  else
    have hp := b.step n
    have hm := b.mono n
    have rh := right hl (n+1) (by omega) t (by omega)
    have le := (b.low n hn (t-(n+1))).1 (by omega)
    have le' := (b.low (n+1) (by omega) (t-(n+1))).1 (by omega)
    have eq := dstep (m+2) n t
    by rw [show m+2+1=m+3 by omega] at eq
       omega
termination_by (t-n).toNat
decreasing_by have := b.lower n; omega

end Profile

def peak4 (n : ℕ) := 2*n+1

theorem peakFive (prev : AtPeak 4 peak4) : AtPeak 5 peak5 :=
  have b : Profile 2 peak5 peak4 :=
    ⟨Or.inl rfl, prev, band5, fun n => by unfold peak5; omega, by decide,
      fun n => by unfold peak5; omega, fun n => by unfold peak5; omega,
      fun n => by unfold peak5 peak4; omega, fun n => by unfold peak4; omega⟩
  fun n hn t => ⟨b.left n hn t, b.right (by decide) n hn t⟩

theorem peakSix (prev : AtPeak 5 peak5) : AtPeak 6 peak6 :=
  have b : Profile 3 peak6 peak5 :=
    ⟨Or.inr rfl, prev, band6, fun n => by unfold peak6; omega, by decide,
      fun n => by unfold peak6; omega, fun n => by unfold peak6; omega,
      fun n => by unfold peak6 peak5; omega, fun n => by unfold peak5; omega⟩
  fun n hn t => ⟨b.left n hn t, b.right (by decide) n hn t⟩

lemma translateD (m n j : ℕ) : D m n (j+1) = (F m n (j+1) : ℤ) - F m n j := by
  simp [D,f, show ¬(↑j:ℤ)+1<0 by omega, show ¬(↑j:ℤ)<0 by omega]

theorem finish {m : ℕ} {p : ℕ → ℕ} (hp : AtPeak m p) (n : ℕ) :
    Unimodal (F m n) :=
  if hn : 0<n then
    ⟨p n,
      fun j hj => by have h := (hp n hn (j+1)).1 (by omega); rw [translateD] at h; omega,
      fun j hj => by have h := (hp n hn (j+1)).2 (by omega); rw [translateD] at h; omega⟩
  else by
    rw [show n=0 by omega, F_symm]
    exact unimodal_zero m

end DK72.Six

namespace DK72
open Six

theorem peakFour : AtPeak 4 peak4 := by
  intro n hn t
  by_cases h0 : t ≤ 0
  · have hneg : f 4 n (t-1)=0 := f_neg _ _ (by omega)
    rw [D,hneg,sub_zero]
    have hz : 0 ≤ f 4 n t := by unfold f; split <;> omega
    omega
  let j := (t-1).toNat
  have eq : t=(j:ℤ)+1 := by unfold j; omega
  rw [eq, translateD]
  have plus := Four.left n j hn
  have minus := Four.right n j
  unfold Four.delta at plus minus
  unfold peak4
  omega

theorem unimodal_five (n : ℕ) : Unimodal (F 5 n) :=
  finish (peakFive peakFour) n

theorem unimodal_six (n : ℕ) : Unimodal (F 6 n) :=
  finish (peakSix (peakFive peakFour)) n

theorem either_six (m n : ℕ) (hs : min m n ≤ 6) : Unimodal (F m n) :=
  if hm : m = 5 then hm.symm ▸ unimodal_five n
  else if hm' : m = 6 then hm'.symm ▸ unimodal_six n
  else if hn : n = 5 then by rw [F_symm,hn]; exact unimodal_five m
  else if hn' : n = 6 then by rw [F_symm,hn']; exact unimodal_six m
  else verified_rectangles m n (Or.inl (by omega))

end DK72


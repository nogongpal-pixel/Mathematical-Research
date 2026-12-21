import QProof.CenterSmall

namespace DK72
namespace Four

def T (r : Nat) : Nat := if 0 < r then r + T (r-6) else 0
termination_by r

def U (r : Nat) : Nat := if 0 < r then r/3 + U (r-8) else 0
termination_by r

def delta (n d : Nat) : Int := (F 4 n (d+1) : Int) - F 4 n d

def formula (n d : Nat) : Int :=
  2*((T (6*n+1-2*d) : Int) + T (6*n-(2*d+3)) - U (8*n+3-2*d) - U (8*n-(2*d+3)))
    - 2*flag (d = 2*n)

theorem T_step (r : Nat) : T r = r + T (r-6) := by
  by_cases h : 0 < r <;> first | rw [T, if_pos h] | simp [show r = 0 by omega]

theorem U_step (r : Nat) : U r = r/3 + U (r-8) := by
  by_cases h : 0 < r <;> first | rw [U, if_pos h] | simp [show r = 0 by omega]

theorem jump (n d : Nat) (hd : n+1 ≤ d) :
    delta (n+1) d = delta n d + diff3 (n+1) (d-(n+1)) + diff3 n (d-(n+1)) := by
  rw [delta, delta, F.eq_3 (d+1) 3 n, F.eq_3 d 3 n, if_pos hd, if_pos (show n+1 ≤ d+1 by omega),
    show d+1-(n+1) = d-(n+1)+1 by omega, ← F_three, ← F_three, show 3+1 = 4 by rfl]
  omega

theorem tail3 (n d : Nat) (hp : 0 < d) (hn : n ≤ d) :
    diff3 n d = 2 * ((↑(4*n+1-2*d : Nat)) - ↑((6*n+3-2*d : Nat)/3)) - 2*flag (d=n) := by
  unfold diff3 flag
  split <;> split <;> split <;> split <;> omega


theorem next (n d : Nat) (hd : 2*(n+1) ≤ d) :
    formula (n+1) d = formula n d + diff3 (n+1) (d-(n+1)) + diff3 n (d-(n+1)) := by
  rw [tail3 _ _ (by omega) (by omega), tail3 _ _ (by omega) (by omega), formula, formula,
    T_step (6*(n+1)+1-2*d), T_step (6*(n+1)-(2*d+3)),
    U_step (8*(n+1)+3-2*d), U_step (8*(n+1)-(2*d+3)),
    show 6*(n+1)+1-2*d-6 = 6*n+1-2*d by omega,
    show 6*(n+1)-(2*d+3)-6 = 6*n-(2*d+3) by omega,
    show 8*(n+1)+3-2*d-8 = 8*n+3-2*d by omega,
    show 8*(n+1)-(2*d+3)-8 = 8*n-(2*d+3) by omega]
  rw [show 4*(n+1)+1-2*(d-(n+1)) = 6*(n+1)+1-2*d by omega,
    show 4*n+1-2*(d-(n+1)) = 6*(n+1)-(2*d+3) by omega,
    show 6*(n+1)+3-2*(d-(n+1)) = 8*(n+1)+3-2*d by omega,
    show 6*n+3-2*(d-(n+1)) = 8*(n+1)-(2*d+3) by omega,
    show flag (d-(n+1)=n+1) = flag (d=2*(n+1)) by unfold flag; split <;> split <;> omega,
    show flag (d=2*n) = 0 from if_neg (by omega), show flag (d-(n+1)=n) = 0 from if_neg (by omega)]
  omega

theorem closed : ∀ n d : Nat, 0 < d → 2*n ≤ d → delta n d = formula n d
  | 0, d, h, _ => by
    simp [delta, F, formula, flag, show d ≠ 0 by omega, show 1-2*d = 0 by omega,
      show (3-2*d)/3 = 0 by omega, show (3-2*d)-8 = 0 by omega, U_step (3-2*d), show U 0 = 0 by rw [U]; decide,
      show T 0 = 0 by rw [T]; decide]
  | n+1, d, hp, hd => by rw [jump n d (by omega), closed n d hp (by omega), next n d hd]

theorem T_inc (r : Nat) : T (r+12) = T r + 2*r + 18 := by
  rw [T_step (r+12), show r+12-6=r+6 by omega, T_step (r+6), show r+6-6=r by omega]
  omega

theorem U_inc (r : Nat) : U (r+24) = U r + r + 15 := by
  rw [U_step (r+24), show r+24-8=r+16 by omega, U_step (r+16), show r+16-8=r+8 by omega,
       U_step (r+8), show r+8-8=r by omega]
  omega

def V (n r : Nat) : Int :=
  (T (2*n+1-2*r) : Int) + T (2*n-(3+2*r)) - U (4*n+3-2*r) - U (4*n-(3+2*r))

theorem V_shift (n r : Nat) (hn : 3 ≤ n) (hr : r ≤ 1) : V (n+6) r = V n r + 2 - 4*(r:Int) := by
  rw [V, V, show 2*(n+6)+1-2*r=2*n+1-2*r+12 by omega,
     show 2*(n+6)-(3+2*r)=2*n-(3+2*r)+12 by omega,
     show 4*(n+6)+3-2*r=4*n+3-2*r+24 by omega,
     show 4*(n+6)-(3+2*r)=4*n-(3+2*r)+24 by omega, T_inc, T_inc, U_inc, U_inc]
  omega

theorem V_val (n : Nat) : V n 0 = ↑((n+2)/3) ∧ V n 1 = -↑((n+1)/3) :=
  if h : n < 9 then
    by have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
       rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [V, T, U]
  else
    let ih := V_val (n-6)
    let h0 := V_shift (n-6) 0 (by omega) (by omega)
    let h1 := V_shift (n-6) 1 (by omega) (by omega)
    by rw [show n-6+6 = n by omega] at h0 h1; omega
termination_by n

theorem U_mono (a b : Nat) (h : a ≤ b) : U a ≤ U b :=
  if hp : 0 < b then
    let ih := U_mono (a-8) (b-8) (by omega)
    by rw [U_step a, U_step b]; omega
  else by rw [show a=b by omega]; exact Nat.le_refl _
termination_by b

theorem central_even (n : Nat) (hn : 0<n) : 0 ≤ delta n (2*n) :=
  let h := (V_val n).1
  by rw [closed _ _ (by omega) (by omega), formula, show flag (2*n=2*n) = 1 from if_pos rfl,
      show 6*n+1-2*(2*n)=2*n+1-2*0 by omega, show 6*n-(2*(2*n)+3)=2*n-(3+2*0) by omega,
      show 8*n+3-2*(2*n)=4*n+3-2*0 by omega, show 8*n-(2*(2*n)+3)=4*n-(3+2*0) by omega]; unfold V at h; omega

theorem central_odd (n : Nat) : delta n (2*n+1) = -(2 : Int)*↑((n+1)/3) :=
  let h := (V_val n).2
  by rw [closed _ _ (by omega) (by omega), formula, show flag (2*n+1=2*n) = 0 from if_neg (by omega),
      show 6*n+1-2*(2*n+1)=2*n+1-2*1 by omega, show 6*n-(2*(2*n+1)+3)=2*n-(3+2*1) by omega,
      show 8*n+3-2*(2*n+1)=4*n+3-2*1 by omega, show 8*n-(2*(2*n+1)+3)=4*n-(3+2*1) by omega]; unfold V at h; omega

theorem right (n d : Nat) (hd : 2*n+1 ≤ d) : delta n d ≤ 0 :=
  let p := 3*n+1-d
  let hv := (V_val p).2
  let h₁ : U (4*p+3-2*1) ≤ U (8*n+3-2*d) :=
    if h : p = 0 then by rw [h, show U (4*0+3-2*1) = 0 by simp [U]]; exact Nat.zero_le _
    else U_mono _ _ (by omega)
  let h₂ := U_mono (4*p-(3+2*1)) (8*n-(2*d+3)) (by omega)
  by rw [closed _ _ (by omega) (by omega), formula, show flag (d=2*n) = 0 from if_neg (by omega),
         show 6*n+1-2*d = 2*p+1-2*1 by omega, show 6*n-(2*d+3) = 2*p-(3+2*1) by omega]
     unfold V at hv
     omega

theorem near_left (n : Nat) : 0 ≤ delta (n+1) (2*n+1) := by
  rw [jump n (2*n+1) (by omega), central_odd, show 2*n+1-(n+1)=n by omega]
  by_cases h0 : n = 0
  · subst n; decide
  have h := (sign3 (n+1) n).1 (by omega)
  have h' : 2 * (↑((n+1)/3) : Int) ≤ diff3 n n := by
    have hq : (n+1)/3 ≤ (2*n-1)/3 := if h1 : n=1 then by subst n; decide
      else Nat.div_le_div_right (by omega)
    simp only [diff3, flag, Nat.min_self]
    split <;> split <;> split <;> omega
  omega

theorem wider (n d : Nat) (hd : d ≤ 2*n) : delta n d ≤ delta (n+1) d :=
  if h : n+1 ≤ d then
    let h₁ := (sign3 n (d-(n+1))).1 (by omega)
    let h₂ := (sign3 (n+1) (d-(n+1))).1 (by omega)
    by rw [jump n d h]; omega
  else by
    rw [delta, delta, F.eq_3 (d+1) 3 n, F.eq_3 d 3 n, show 3+1 = 4 by rfl, if_neg h]
    omega

theorem left : ∀ n d : Nat, 0 < n → d ≤ 2*n → 0 ≤ delta n d
  | 0, _, hn, _ => False.elim (Nat.not_lt_zero _ hn)
  | n+1, d, _, hd =>
    if h : d = 2*(n+1) then by rw [h]; exact central_even _ (by omega)
    else if h' : d = 2*n+1 then by rw [h']; exact near_left n
    else if h0 : n = 0 then by
      rw [show d=0 by omega, h0]; simp [delta, F]
    else Int.le_trans (left n d (by omega) (by omega)) (wider n d (by omega))

end Four

/-- At width four the peak can be chosen at 2*n+1 for every positive n. -/
theorem unimodal_four (n : Nat) : Unimodal (F 4 n) :=
  if hn : n = 0 then
    ⟨0, fun j h => False.elim (Nat.not_lt_zero _ h), fun j _ => by simp [hn, F]⟩
  else
    ⟨2*n+1,
      fun j hj => by have h := Four.left n j (by omega) (by omega); unfold Four.delta at h; omega,
      fun j hj => by have h := Four.right n j hj; unfold Four.delta at h; omega⟩

end DK72


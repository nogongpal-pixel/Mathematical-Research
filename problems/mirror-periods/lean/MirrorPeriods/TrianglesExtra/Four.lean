module

public import MirrorPeriods.TrianglesExtra.Alternating

/-!
# Existence of the four-part family via three consecutive turns
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def triple (t e : ℕ) := t ::ₘ t ::ₘ {t-e}

def four (t e : ℕ) := (t+1-e) ::ₘ triple t e

def slopeOne : V := (1,1)

def bundle (a t : ℕ) := dot (-ex) t + dot (-ey) (t-1) + dot (hyp a (a+1)) 1

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}
variable {t e r : ℕ}
theorem triple_top (t e : ℕ) : largest (triple t e) = t := by
  rw [triple,largest_cons,largest_cons,largest_singleton]
  omega

theorem triple_pos (ht : 2 ≤ t) (he : e ≤ 1) : Positive (triple t e) := by
  intro x hx
  simp [triple] at hx
  omega

theorem four_size (he : e ≤ 1) (ha : a+e = 2*t) :
    (four t e).sum = 2*a+1 := by
  simp only [four,triple,sum_cons,sum_singleton]
  omega

theorem triple_flip (ht : 2 ≤ t) (he : e ≤ 1) :
    flips t (triple t e) = attachPart e 0 := by
  rw [triple,flips_cons,flips_cons,show ({t-e} : Multiset ℕ) = (t-e) ::ₘ 0 by rfl,
    flips_cons,flips_zero,show t-(t-e) = e by omega]
  simp [attachPart]

theorem slope_one_prim : Prim slopeOne := by
  exact ⟨ex,height_ex _⟩

theorem slope_one_last (a : ℕ) : det slopeOne (hyp a (a+1)) = -1 := by
  simp [slopeOne,det,hyp]

theorem bundle_away (a t : ℕ) : Away slopeOne (bundle a t) := by
  exact ((away_dot (show det slopeOne (-ex) ≠ 0 by decide) _).add
    (away_dot (show det slopeOne (-ey) ≠ 0 by decide) _)).add
    (away_dot (show det slopeOne (hyp a (a+1)) ≠ 0 by rw [slope_one_last]; decide) _)

theorem bundle_spread (a t : ℕ) : spread slopeOne (bundle a t) = (t:ℤ) := by
  rw [bundle,spread_add,spread_add,spread_dot,spread_dot,spread_dot,slope_one_last,
    show det slopeOne (-ex) = 1 by decide,show det slopeOne (-ey) = -1 by decide]
  norm_num

theorem bundle_shift (a t : ℕ) : relabel (fan slopeOne 3) (bundle a t) =
    dot (2,3) t + dot (-ey) (t-1) + dot (hyp a (a+1)) 1 := by
  have h₁ : bend slopeOne 3 (-ex) = (2,3) := by rw [bend_formula]; decide
  have h₂ : det slopeOne (hyp a (a+1)) ≤ 0 := by rw [slope_one_last]; decide
  simp only [bundle,_root_.map_add,relabel_dot,fan_apply,h₁,bend_still h₂,
    bend_still (show det slopeOne (-ey) ≤ 0 by decide)]

theorem four_stage (ht : 2 ≤ t) (he : e ≤ 1) (ha : a+e = 2*t) :
    Orbit (flag slopeOne (triple t e) + bundle a t) := by
  rw [turn_block slope_one_prim (bundle_away a t) (by omega) (bundle_spread a t)
    (triple_pos ht he) (triple_top _ _).le,triple_flip ht he]
  rw [show (triple t e).card = 3 by simp [triple],Nat.cast_ofNat,bundle_shift]
  have hh := chain_orbit (show det (2,3) (-slopeOne) = 1 by decide) he (t-1)
  have hz : lastRay (2,3) (-slopeOne) (t-1) e = hyp a (a+1) := by
    ext <;> simp [slopeOne,lastRay,hyp] <;> omega
  rw [chain,hz,show twin (2,3) (-slopeOne) = -ey by decide,show t-1+1 = t by omega] at hh
  change Orbit (dot (-slopeOne) e + _)
  convert hh using 1
  ac_rfl

def firstFan (a t e : ℕ) :=
  flag ey (triple t e) + dot (-ey) (t-1) + dot (hyp a (a+1)) 1

theorem first_away (a t e : ℕ) : Away ex (firstFan a t e) := by
  exact ((away_flag (show det ex ey ≠ 0 by decide) _).add
    (away_dot (show det ex (-ey) ≠ 0 by decide) _)).add
    (away_dot (show det ex (hyp a (a+1)) ≠ 0 by simp [det,ex,hyp]; omega) _)

theorem first_spread (he : e ≤ 1) (ha : a+e = 2*t) :
    spread ex (firstFan a t e) = (a:ℤ)+t := by
  simp only [firstFan,spread_add,spread_flag,spread_dot,triple,sum_cons,sum_singleton]
  rw [show det ex ey = 1 by decide,show det ex (-ey) = -1 by decide,
    show det ex (hyp a (a+1)) = -((a:ℤ)+1) by simp [det,ex,hyp],max_eq_right (by omega : -((a:ℤ)+1) ≤ 0)]
  norm_num
  omega

theorem four_stage_one (ht : 2 ≤ t) (he : e ≤ 1) (ha : a+e = 2*t) :
    Orbit (dot ex a + firstFan a t e) := by
  rw [turn_single (x := a) (y := t) prim_ex (first_away _ _ _) (by omega) (first_spread he ha)]
  have h₁ : bend ex 1 ey = slopeOne := by rw [bend_formula]; decide
  have h₂ : det ex (hyp a (a+1)) ≤ 0 := by simp [det,ex,hyp]
  simp only [firstFan,_root_.map_add,relabel_flag,relabel_dot,fan_apply,h₁,bend_still h₂,
    bend_still (show det ex (-ey) ≤ 0 by decide)]
  have hh := four_stage ht he ha
  rw [bundle] at hh
  convert hh using 1
  ac_rfl

theorem two_sides (ha : 0 < a) : Sides a (2*a+1) := by
  exact ⟨ha,Nat.succ_pos _,(Nat.coprime_mul_right_add_right _ _ _).mpr (Nat.coprime_one_right _)⟩

theorem familyF (ht : 2 ≤ t) (he : e ≤ 1) (ha : a+e = 2*t) :
    Realized a (2*a+1) {a} (four t e) := by
  have hp : 0 < a := by omega
  have hx : 0 < t+1-e := by omega
  rw [← orbit_triangle (two_sides hp) (sum_singleton _) (four_size he ha),triangle_row,four,
    show (t+1-e) ::ₘ triple t e = attachPart (t+1-e) (triple t e) by simp [attachPart,hx.ne'],flag_attach]
  have hd : bend ey 1 (hyp a (2*a+1)) = hyp a (a+1) := by
    rw [bend_row]
    ext <;> simp [hyp]
    omega
  rw [turn_empty (x := t+1-e) (y := t-1) prim_ey (row_away hp _ _) (by omega)
    (by rw [spread_rows]; omega) (by rw [triple_top]; omega)]
  simp only [rowRest,_root_.map_add,relabel_flag,relabel_dot,fan_apply,bend_col,hd]
  have hh := four_stage_one ht he ha
  rw [dot_pos ex hp,firstFan] at hh
  convert hh using 1
  ac_rfl

end MirrorPeriods.Triangles.ZM

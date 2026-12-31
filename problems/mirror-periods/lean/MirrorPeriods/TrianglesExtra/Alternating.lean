module

public import MirrorPeriods.TrianglesExtra.DiagonalExample

/-!
# Reduction of the four-part core to a segment or a basic triangle
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def twin (n m : V) := -n + (-2:ℤ) • m

def lastRay (n m : V) (r e : ℕ) := -n + (2*(r:ℤ) - e) • m

def chain (n m : V) (r e : ℕ) :=
  dot n (r+1) + (dot (twin n m) r + dot m e + dot (lastRay n m r e) 1)

variable {r e : ℕ}

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}
variable {A B D : Tags}
theorem twin_det (h : det n m = 1) : det n (twin n m) = -2 := by
  rw [twin,det_add,det_neg,det_self,det_smul,h]
  decide

theorem last_det (h : det n m = 1) (r e : ℕ) :
    det n (lastRay n m r e) = 2*(r:ℤ) - e := by
  rw [lastRay,det_add,det_neg,det_self,det_smul,h]
  ring

theorem twin_basis (h : det n m = 1) : det (twin n m) (m+n) = 1 := by
  simp only [twin,det_add,add_det,neg_det,smul_det,det_self,det_flip m n,h]
  decide

theorem twin_twice (n m : V) : twin (twin n m) (m+n) = -n := by
  ext <;> simp [twin] <;> ring

theorem bend_twin (h : det n m = 1) : bend n 1 (twin n m) = twin n m := by
  exact bend_still (by rw [twin_det h]; decide) 1

theorem bend_axis (h : det n m = 1) : bend n 1 m = m+n := by
  rw [bend_formula,h,max_eq_left (by decide : (0:ℤ) ≤ 1),one_mul,one_smul]

theorem bend_last (h : det n m = 1) (he : e ≤ 1) (r : ℕ) :
    bend n 1 (lastRay n m (r+1) e) = lastRay (twin n m) (m+n) r e := by
  rw [bend_formula,last_det h,max_eq_left (by omega),one_mul]
  ext <;> simp [twin,lastRay] <;> ring

theorem chain_base (h : det n m = 1) (he : e ≤ 1) : Orbit (chain n m 0 e) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
  · simpa only [chain,lastRay,Nat.cast_zero,mul_zero,sub_zero,zero_smul,add_zero,dot_zero,zero_add] using
    Orbit.segment (show Prim n from ⟨tan m,by rw [height_tan,h]⟩)
  have hz : lastRay n m 0 1 = -(n+m) := by simp [lastRay,add_comm]
  rw [chain,hz,dot_zero,zero_add,zero_add,← add_assoc]
  exact Orbit.unimodular h

theorem chain_step (h : det n m = 1) (he : e ≤ 1) (r : ℕ) :
    Orbit (chain n m (r+1) e) ↔ Orbit (chain (twin n m) (m+n) r e) := by
  have hn : Prim n := ⟨tan m,by rw [height_tan,h]⟩
  let D := dot (twin n m) (r+1) + dot m e + dot (lastRay n m (r+1) e) 1
  have hd : 0 < det n (lastRay n m (r+1) e) := by rw [last_det h]; omega
  have hD : Away n D := ((away_dot (show det n (twin n m) ≠ 0 by rw [twin_det h]; decide) _).add
    (away_dot (show det n m ≠ 0 by omega) _)).add (away_dot hd.ne' _)
  have hw : spread n D = ((r+1+1:ℕ):ℤ)+r := by
    rw [show D = _ from rfl,spread_add,spread_add,spread_dot,spread_dot,spread_dot,
      twin_det h,h,max_eq_left hd.le,last_det h]
    norm_num
    omega
  rw [chain,turn_single (x := r+1+1) (y := r) hn hD (by omega) hw,chain]
  simp only [D,_root_.map_add,relabel_dot,fan_apply,bend_twin h,bend_axis h,bend_last h he,twin_twice]
  apply iff_of_eq
  congr 1
  ac_rfl

theorem chain_orbit (h : det n m = 1) (he : e ≤ 1) (r : ℕ) : Orbit (chain n m r e) := by
  induction r generalizing n m
  · exact chain_base h he
  case succ r ih => exact (chain_step h he r).mpr (ih (twin_basis h))

end MirrorPeriods.Triangles.ZM

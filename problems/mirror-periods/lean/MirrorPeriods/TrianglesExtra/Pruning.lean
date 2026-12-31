module

public import MirrorPeriods.TrianglesExtra.Cores

/-!
# Deleting and restoring every full horizontal part
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

open Kind

def prune (a : ℕ) (R : Multiset ℕ) := R.filter (· ≠ a)

def extendBy (a k : ℕ) (R : Multiset ℕ) := replicate k a + R

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
variable {s t : Kind}
variable {δ : Residue}
@[simp] theorem extendBy_zero (a : ℕ) (R : Multiset ℕ) : extendBy a 0 R = R := by
  simp [extendBy]

theorem extendBy_succ (a k : ℕ) (R : Multiset ℕ) : extendBy a (k+1) R = a ::ₘ extendBy a k R := by
  rw [extendBy,replicate_succ,cons_add,extendBy]

theorem prune_extendBy (h : largest R < a) (k : ℕ) : prune a (extendBy a k R) = R := by
  induction k
  · rw [extendBy_zero,prune,filter_eq_self]
    exact fun _ hi => (lt_of_le_of_lt (le_largest hi) h).ne
  case succ k ih =>
    rw [extendBy_succ,prune,filter_cons_of_neg _ (by simp)]
    exact ih

theorem Sides.shift (u : Sides a b) (k : ℕ) : Sides a (b+a*k) := by
  induction k
  · simpa
  case succ k ih =>
    rw [Nat.mul_succ,← add_assoc]
    exact ih.add

theorem Realized.expand (h : Realized a b L R) (u : Sides a b) (k : ℕ) :
    Realized a (b+a*k) L (extendBy a k R) := by
  induction k
  · simpa
  case succ k ih =>
    obtain ⟨hl,hr,_,_,hm⟩ := ih.facts (u.shift k)
    rw [Nat.mul_succ,← add_assoc,extendBy_succ,alpha (u.shift k) hl hr hm]
    exact ih

theorem Realized.split (h : Realized a b L R) (u : Sides a b) (ha : 1 < a) :
    ∃ d k U, Core a d L U ∧ b = d+a*k ∧ R = extendBy a k U := by
  induction b using Nat.strong_induction_on generalizing R
  rename_i b ih
  obtain ⟨hl,hr,_,_,hm⟩ := h.facts u
  rcases hm.eq_or_lt with he|he
  swap
  · exact ⟨b,0,R,⟨u,h,he⟩,by simp,by simp⟩
  obtain ⟨R',rfl⟩ := exists_cons_of_mem (a:=a) (s:=R)
    (by rw [← he]; exact largest_mem (by rw [hr]; exact u.right))
  rw [sum_cons,add_comm] at hr
  subst b
  have hv := u.nonzero ha
  rw [Nat.add_mod_right] at hv
  have us : Sides a R'.sum := ⟨u.left,hv.trans_le (Nat.mod_le ..),Nat.coprime_add_self_right.mp u.coprime⟩
  rw [largest_cons,max_le_iff] at hm
  rw [alpha us hl rfl hm.2] at h
  obtain ⟨d,k,U,hu,hb,he'⟩ := ih _ (by omega) h us
  exact ⟨d,k+1,U,hu,by rw [hb,Nat.mul_succ,← add_assoc],by rw [extendBy_succ,he']⟩

theorem Realized.pruned (h : Realized a b L R) (u : Sides a b) (ha : 1 < a) :
    Core a (prune a R).sum L (prune a R) ∧ (prune a R).sum % a = b%a ∧
    (prune a R).sum ≤ b ∧ R = extendBy a ((b-(prune a R).sum)/a) (prune a R) := by
  obtain ⟨d,k,U,hu,rfl,rfl⟩ := h.split u ha
  rw [prune_extendBy hu.strict,(hu.poly.facts hu.sides).2.1,Nat.add_mul_mod_self_left,
    Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ u.left]
  exact ⟨hu,rfl,Nat.le_add_right ..,rfl⟩

def Kind.output (s : Kind) (δ : Residue) (a b : ℕ) :=
  extendBy a ((b-s.baseLength δ a)/a) (s.partsY δ a)

theorem Kind.pruned (s : Kind) (δ : Residue) (ha : 4 ≤ a) (b : ℕ) :
    prune a (s.output δ a b) = s.partsY δ a := by
  exact prune_extendBy (s.core δ ha).2.strict _

theorem Kind.output_inj (ha : 4 ≤ a) (he : s.output δ a b = t.output δ a b) : s = t := by
  apply partsY_inj (δ:=δ) ha
  rw [← s.pruned δ ha b,← t.pruned δ ha b,he]

theorem Kind.extended (s : Kind) (ha : 4 ≤ a) (hr : b%a = δ.value a) (hb : s.baseLength δ a ≤ b) :
    Realized a b (s.left a) (s.output δ a b) := by
  obtain ⟨he,hc⟩ := s.core δ ha
  have hd := (Nat.modEq_iff_dvd' hb).mp (he.trans hr.symm)
  have hx := hc.poly.expand hc.sides ((b-s.baseLength δ a)/a)
  rwa [Nat.mul_div_cancel' hd,Nat.add_sub_of_le hb] at hx

theorem six_iff (ha : 4 ≤ a) (he : b%a = δ.value a) :
    Realized a b L R ↔ ∃ s : Kind, s.baseLength δ a ≤ b ∧ L = s.left a ∧ R = s.output δ a b := by
  constructor
  · intro h
    obtain ⟨hu,hm,hb,hx⟩ := h.pruned (Residue.sides ha he) (by omega)
    obtain ⟨s,hL,hR⟩ := hu.six ha (hm.trans he)
    have ht := (s.core δ ha).2
    have hd : (prune a R).sum = s.baseLength δ a := by rw [hR,(ht.poly.facts ht.sides).2.1]
    rw [hd,hR] at hx
    exact ⟨s,hd ▸ hb,hL,hx⟩
  rintro ⟨s,hs,rfl,rfl⟩
  exact s.extended ha he hs

end MirrorPeriods.Triangles.ZM

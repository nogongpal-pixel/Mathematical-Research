module

public import MirrorPeriods.TrianglesExtra.Pruning

/-!
# A bijection from the rows up to the requested base length
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

open Kind

def allRows : Finset Kind := {A,B,C,D,E,F}

def singleRows : Finset Kind := {D,E,F}

def eligible (rows : Finset Kind) (δ : Residue) (a b : ℕ) :=
  rows.filter (fun s => s.baseLength δ a ≤ b)

variable {T : ℕ → ℤ} {a b c i j k l r x y w : ℕ} {L R : Multiset ℕ}
variable {s t : Kind}
variable {δ : Residue}
@[simp] theorem allRows_mem (s : Kind) : s ∈ allRows := by
  cases s <;> simp [allRows]

theorem Kind.vertical_single (s : Kind) (ha : 4 ≤ a) : s.left a = {a} ↔ s ∈ singleRows := by
  have hc : s ∉ singleRows → (s.left a).card ≠ 1 := by
    cases s <;> simp [singleRows,left,halves]; omega
  constructor
  · intro he
    by_contra hn
    apply hc hn
    rw [he,Multiset.card_singleton]
  intro hs
  simp only [singleRows,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl <;> rfl

abbrev Present (δ : Residue) (a b : ℕ) := {s : Kind // s.baseLength δ a ≤ b}

theorem Present.exists (q : Present δ a b) (ha : 4 ≤ a) (he : b%a = δ.value a) :
    ∃ f : Polys a b, parts ex f.val = q.val.left a ∧ parts ey f.val = q.val.output δ a b := by
  obtain ⟨f,hf,hu,hx,hy⟩ := q.val.extended ha he q.property
  exact ⟨⟨f,hf,hu⟩,hx,hy⟩

def presentMap (ha : 4 ≤ a) (he : b%a = δ.value a) (q : Present δ a b) : Polys a b :=
  (q.exists ha he).choose

theorem present_bij (ha : 4 ≤ a) (he : b%a = δ.value a) : Function.Bijective (presentMap ha he) := by
  constructor
  · intro q r hh
    apply Subtype.ext
    apply Kind.output_inj (δ:=δ) (b:=b) ha
    rw [← (q.exists ha he).choose_spec.2,← (r.exists ha he).choose_spec.2]
    exact congrArg (fun f : Polys a b => parts ey f.val) hh
  intro f
  have hh : Realized a b (parts ex f.val) (parts ey f.val) := ⟨_,f.property.1,f.property.2,rfl,rfl⟩
  obtain ⟨s,hb,hx,hy⟩ := (six_iff ha he).mp hh
  let q : Present δ a b := ⟨s,hb⟩
  obtain ⟨hu,hv⟩ := (q.exists ha he).choose_spec
  exact ⟨q,Subtype.ext (Triangle.unique (Residue.sides ha he) (presentMap ha he q).property.1
    f.property.1 (presentMap ha he q).property.2 f.property.2 (hu.trans hx.symm) (hv.trans hy.symm))⟩

def enumerate (ha : 4 ≤ a) (he : b%a = δ.value a) :
    Polys a b ≃ ↥(eligible allRows δ a b) := by
  refine (Equiv.ofBijective _ (present_bij ha he)).symm.trans (Equiv.subtypeEquivRight ?_)
  intro s
  simp [eligible]

def enumerateSingle (ha : 4 ≤ a) (he : b%a = δ.value a) :
    SingletonPolys a b ≃ ↥(eligible singleRows δ a b) := by
  let g := Equiv.ofBijective _ (present_bij ha he)
  let h : {q : Present δ a b // q.val ∈ singleRows} ≃ SingletonPolys a b :=
    Equiv.subtypeEquiv g (fun q => by
      show q.val ∈ singleRows ↔ parts ex (q.exists ha he).choose.val = {a}
      rw [(q.exists ha he).choose_spec.1,Kind.vertical_single _ ha])
  refine h.symm.trans ((Equiv.subtypeSubtypeEquivSubtypeInter _ (· ∈ singleRows)).trans
    (Equiv.subtypeEquivRight ?_))
  intro s
  simp [eligible,and_comm]

theorem six_rows (ha : 4 ≤ a) (he : b%a = δ.value a) :
    Z a b = (eligible allRows δ a b).card ∧ Zstar a b = (eligible singleRows δ a b).card := by
  rw [Z,Zstar,Nat.card_congr (enumerate ha he),Nat.card_congr (enumerateSingle ha he),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe]
  exact ⟨rfl,rfl⟩

theorem largeBase (s : Kind) (δ : Residue) (ha : 4 ≤ a) : s.baseLength δ a < a^2 := by
  obtain ⟨d,rfl⟩ : ∃ d, a = d+4 := ⟨a-4,by omega⟩
  cases δ <;> cases s <;> simp only [baseLength,plus,minus,
    show d+4-1=d+3 by omega,show 2*(d+4)-1=2*d+7 by omega,
    show (d+4)^2-1=d*d+8*d+15 by rw [show (d+4)^2=d*d+8*d+15+1 by ring,Nat.add_sub_cancel]] <;> nlinarith

theorem six_stable (ha : 4 ≤ a) (he : b%a = δ.value a) (hb : a^2-1 ≤ b) :
    Z a b = 6 ∧ Zstar a b = 3 := by
  have hh (U : Finset Kind) : eligible U δ a b = U :=
    filter_true_of_mem (fun s _ => by have := largeBase s δ ha; omega)
  rw [(six_rows ha he).1,(six_rows ha he).2,hh,hh]
  decide

theorem nine (hk : 4 ≤ k) (ha : (k+1)^2 < a) (he : a%k = δ.value k) : Z a (a+k) = 9 := by
  obtain ⟨hz,hs⟩ := six_stable hk he ((Nat.sub_le _ _).trans (by nlinarith))
  rw [actual_diag (Residue.sides hk he) ha,hz,hs]
  split <;> omega

theorem six_small : Z 4 9 = 5 ∧ Zstar 4 9 = 2 := by
  have h := six_rows (a:=4) (b:=9) (δ:=.pos) (by decide) (by decide)
  rw [h.1,h.2]
  decide

theorem four_realized (ha : 5 ≤ a) : Z a (2*a+1) = 4 ∧ Zstar a (2*a+1) = 2 := by
  have he : (2*a+1)%a = Residue.pos.value a := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]; rfl
  have hc : 2*a+1 < (a-1)^2 := by
    obtain ⟨d,rfl⟩ : ∃ d, a = d+5 := ⟨a-5,by omega⟩
    rw [show d+5-1=d+4 by omega]
    nlinarith
  have hv : 2*a+1 < a*(a-1)+1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ a by omega)]
  have hh : eligible allRows .pos a (2*a+1) = {A,B,D,F} := by
    ext s
    rw [eligible,mem_filter]
    cases s <;> simp [Kind.baseLength,Kind.plus] <;> omega
  have hu : eligible singleRows .pos a (2*a+1) = {D,F} := by
    ext s
    rw [eligible,mem_filter]
    cases s <;> simp [singleRows,Kind.baseLength,Kind.plus] <;> omega
  obtain ⟨hx,hy⟩ := six_rows (by omega) he
  rw [hx,hy,hh,hu]
  decide

end MirrorPeriods.Triangles.ZM

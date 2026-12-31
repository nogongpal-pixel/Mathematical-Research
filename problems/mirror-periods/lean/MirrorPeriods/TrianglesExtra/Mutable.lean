module

public import MirrorPeriods.TrianglesExtra.RankOne

/-!
# Zero mutability and the strict-path criterion
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Triangles.ZM

/-! In a rank two lattice a nonconstant integral affine height has a
primitive normal and a nonzero integer slope. The factor on the saturated
kernel is a monomial times a binomial power. A constant-height move may
use an earlier zero-mutable factor. Repeated multiplication or division
gives the general constant height. -/
mutual
  inductive ZeroMutable : LP → Prop
    | line {n : V} (hn : Prim n) (u : V) (k : ℕ) : ZeroMutable (mon u * bin n ^ k)
    | product {f g : LP} (hf : ZeroMutable f) (hg : ZeroMutable g) : ZeroMutable (f*g)
    | reduce {f : LP} (hi : Irreducible f) (hr : Route f) : ZeroMutable f

  inductive Route : LP → Prop
    | finish : Route 1
    | step {f g : LP} {n : V} {c p z : ℤ} {k : ℕ}
        (hn : Prim n) (hp : p ≠ 0) (hk : z ≠ 0 ∨ k ≠ 0)
        (hm : RankOne n c p z k f g) (hg : Route g) : Route f
    | multiply {f g : LP} (hg : ZeroMutable g) (hc : ∃ u ≠ 0, g.coeff u ≠ 0)
        (h : Route (g*f)) : Route f
    | divide {f g : LP} (hg : ZeroMutable g) (hc : ∃ u ≠ 0, g.coeff u ≠ 0)
        (h : Route f) : Route (g*f)
end

/-- A small set of moves suffices on an irreducible input. -/
inductive Descent : LP → Prop
  | finish : Descent 1
  | translate {f : LP} (h : Descent f) (u : V) : Descent (mon u * f)
  | step {f g : LP} {n : V} {c p : ℤ} (hn : Prim n) (hp : p ≠ 0)
      (hm : Move n c p f g) (hg : Descent g) : Descent f

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}

theorem ZeroMutable.pieces (h : ZeroMutable f) : Pieces f := by
  refine ZeroMutable.rec (motive_1 := fun x _ => Pieces x) (motive_2 := fun x _ => Pieces x)
    ?_ ?_ ?_ Pieces.one ?_ ?_ ?_ h
  · exact fun hn u k => (Pieces.base u).mul ((StrictPath.start hn).pieces.pow k)
  · exact fun _ _ hf hg => hf.mul hg
  · exact fun _ _ hr => hr
  · exact fun hn _ _ hm _ hg => hg.rankOne hn hm.symm
  · exact fun _ _ _ hg hh => hg.quotient hh
  exact fun _ _ _ hg hh => hg.mul hh

theorem Route.translate (h : Route f) (u : V) : Route (mon u * f) := by
  by_cases hu : u = 0
  · simpa [hu]
  obtain ⟨n,hn,r,rfl⟩ := tangent_multiple hu
  refine Route.step hn one_ne_zero (Or.inl one_ne_zero) (first_shear _ _) ?_
  refine Route.step hn (by decide : (-1:ℤ) ≠ 0) (Or.inl one_ne_zero) (second_shear _ (-r) _) ?_
  simpa only [neg_smul,← mul_assoc,mon_mul,neg_add_cancel,mon_zero,one_mul] using h

theorem Descent.route (h : Descent f) : Route f := by
  induction h
  · exact Route.finish
  case translate h u ih => exact ih.translate u
  case step hn hp h _ ih => exact Route.step hn hp (Or.inr one_ne_zero) (rankOne_bin.mpr h) ih

theorem Descent.linear (h : Descent f) (e : V ≃+ V) : Descent (change e f) := by
  induction h
  · rw [map_one]; exact Descent.finish
  case translate h u ih =>
    rw [map_mul,change_mon]
    exact ih.translate _
  case step hn hp h _ ih =>
    obtain ⟨m,q,hm,hq,hh⟩ := h.conjugate hn hp e
    exact Descent.step hm hq hh ih

theorem StrictPath.descent (h : StrictPath f) : Descent f := by
  induction h
  case start hn => exact Descent.step hn one_ne_zero (bin_level_move _ 1) .finish
  case translate h u ih => exact ih.translate _
  case linear h e ih => exact ih.linear _
  case step hf hn h hs ht ih => exact Descent.step hn (by decide) h.symm ih

theorem StrictPath.mutable (h : StrictPath f) : ZeroMutable f := by
  exact .reduce h.prime.irreducible h.descent.route

theorem Pieces.mutable (h : Pieces f) : ZeroMutable f := by
  induction h
  case base u => simpa using ZeroMutable.line prim_ex u 0
  case adjoin hp _ ih => exact ZeroMutable.product hp.mutable ih

theorem zero_iff_pieces : ZeroMutable f ↔ Pieces f := by
  exact ⟨ZeroMutable.pieces,Pieces.mutable⟩

theorem zero_iff_path (hi : Irreducible f) : ZeroMutable f ↔ StrictPath f := by
  exact ⟨fun h => h.pieces.path hi,StrictPath.mutable⟩

theorem ZeroMutable.move (h : ZeroMutable f) (hn : Prim n) (hm : Move n c p f g) :
    ZeroMutable g := by
  exact (h.pieces.move hn hm).mutable

theorem ZeroMutable.translate (h : ZeroMutable f) (u : V) : ZeroMutable (mon u * f) := by
  exact (h.pieces.translate u).mutable

theorem ZeroMutable.linear (h : ZeroMutable f) (e : V ≃+ V) : ZeroMutable (change e f) := by
  exact (h.pieces.basis e).mutable

theorem RankOne.mutable_iff {z : ℤ} {k : ℕ} (h : RankOne n c p z k f g) (hn : Prim n) :
    ZeroMutable f ↔ ZeroMutable g := by
  exact ⟨fun hf => (hf.pieces.rankOne hn h).mutable,fun hg => (hg.pieces.rankOne hn h.symm).mutable⟩

theorem Move.mutable_iff (h : Move n c p f g) (hn : Prim n) : ZeroMutable f ↔ ZeroMutable g := by
  exact ⟨fun hf => hf.move hn h,fun hg => hg.move hn h.symm⟩

end MirrorPeriods.Triangles.ZM

import FieldTest
import MonitorScale

/-!
# Conditional root limits from static weights and one-step estimates

The hypotheses do not refer to any number of solutions, path probabilities,
or the distribution of final matchings. The separate comparison with the
ordinary sequence Q explicitly takes its ordinary root theorem as an input.
-/
namespace QueensGrid
open QueensGreedy QueensGrowth QueensTrack

variable {c : Int}

/-- A deterministic approximation problem for the initial rational
weights and the factorial expression in WeightEnergy. -/
def Approximation (c : Int) : Prop :=
  ∀ u v, Below u v → ∀ m, 0 < m → ∃ H, 0 < H ∧
    Eventually (fun k => ∃ f : Density k, Balanced f c H ∧
      EnergyAt f c m (priceTarget k c u v m))

/-- Fixed H controls weight regularity. The scale B can depend on
the board and clears the denominators of signed observables. -/
def Tracking (c : Int) : Prop :=
  ∀ H, 0 < H → ∃ d C, Eventually (fun k => ∀ f : Density k, Balanced f c H →
    ∃ (B : Nat) (xs : List Signal), 0 < B ∧ xs.length ≤ (2*k+1)^3 ∧
      (∀ g ∈ xs, (g []).natAbs ≤ B) ∧ FieldTest f c d C B xs)

theorem price_lower (hc : c=0 ∨ c=1) (init : Approximation c) (track : Tracking c)
    {u v m : Nat} (h : Below u v) (hm : 0 < m) :
    Eventually (fun k => priceTarget k c u v m ≤ (2^k)^2 * A k c ^ (8*m)) := by
  obtain ⟨H,hH,Nf,fam⟩ := init u v h m hm
  obtain ⟨d,C,Ns,fields⟩ := track H hH
  obtain ⟨Np,plans⟩ := regular_plans hH
  obtain ⟨Nm,monitors⟩ := eventual_monitor d C
  obtain ⟨Nw,wide⟩ := width_eventually 20
  refine ⟨Nf+Ns+Np+Nm+Nw+2^(192*m)+256,?_⟩
  intro k hk
  have power : 0 < 2^(192*m) := Nat.pow_pos (by decide)
  obtain ⟨f,bal,energy⟩ := fam k (by omega)
  obtain ⟨B,xs,hB,few,start,test⟩ := fields k (by omega) f bal
  obtain ⟨mon,sig,off,step,loss,lim⟩ := monitors k (by omega) xs B hB few start
  obtain ⟨plan,reg⟩ := plans k (by omega)
  have ok := local_of_field hc (reg f c bal) test sig off step loss lim
  have hw : 8 ≤ width k := by
    have high := (Nat.le_log2 (by omega : k ≠ 0)).mpr (show 2^8 ≤ k by omega)
    unfold width
    omega
  exact local_lower hc (by omega) hw (wide k (by omega)) (by omega) bal.strict energy ok

theorem root_cut (hc : c=0 ∨ c=1) (init : Approximation c) (track : Tracking c) :
    RootTests c (fun k => A k c) Below Above := by
  refine ⟨?_,upper_cut hc⟩
  intro a b hab
  obtain ⟨u,v,huv,gap⟩ := rounded.lower_round a b hab
  exact lower_test hab.1 huv.2.1 gap
    (price_lower hc init track huv (Nat.mul_pos hab.1 huv.2.1))

theorem both_limits (hc : c=0 ∨ c=1) (init : Approximation c) (track : Tracking c)
    (a : Nat → Nat) (counts : ∀ k, CountsN (orderNat k c) (a k)) :
    RootTests c a Below Above ∧
    RootTests c (fun k => a k / 2^k) (halfTest Below) (halfTest Above) :=
  counts_of_tests hc (root_cut hc init track) a counts

theorem compare_ordinary (hc : c=0 ∨ c=1) (init : Approximation c) (track : Tracking c)
    (ord : OrdinaryRoots Below Above) (a : Nat → Nat)
    (counts : ∀ k, CountsN (orderNat k c) (a k)) :
    SameRate (fun k => a k ^ 4) (fun k => Q (orderNat k c)) :=
  same_rate_of_tests hc rounded ⟨1,66,below_pos⟩ located ord
    (both_limits hc init track a counts).1

#print axioms both_limits
#print axioms compare_ordinary
end QueensGrid

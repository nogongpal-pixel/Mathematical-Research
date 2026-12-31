module

public import MirrorPeriods.Absolute.Convolution

/-!
# The six small relations and the true component of the sign counterexample
-/

@[expose] public section
noncomputable section
open MvPowerSeries Finset
namespace MirrorPeriods.BS

open MirrorPeriods.Rows

def boxList : Finset Exponent := {0,a,b,c,d,m}

theorem box_iff (k : Exponent) : V k = 0 ∧ k ≤ m ↔ k ∈ boxList := by
  simp [kernel_iff,boxList,Finsupp.le_def,Finsupp.ext_iff,Fin.forall_fin_succ,
    m,a,b,c,d,indexOf]
  constructor
  · rintro ⟨⟨h₁,h₂,h₃,h₄⟩,h⟩
    by_cases u : k 0 = 0 <;> by_cases v : k 3 = 0 <;> by_cases w : k 4 = 0 <;> grind only
  rintro (h|h|h|h|h|h) <;> grind only

def tableEntry (k : Exponent) : ℚ × ℚ × ℚ :=
  (coeff k φ₀,harmonic (k 4+k 5) - harmonic (k 4),coeff k φ₃₁)

theorem six_values : tableEntry 0 = (1,0,0) ∧ tableEntry a = (2,0,0) ∧
    tableEntry b = (2,1,2) ∧ tableEntry c = (2,0,0) ∧
    tableEntry d = (2,1,2) ∧ tableEntry m = (8,1/2,4) := by
  norm_num [tableEntry,coeff_apply,φ₀,φ₃₁,kernel_iff,a,b,c,d,m,indexOf,comb,
    Nat.factorial,harmonic,sum_range_succ]

theorem indecomposable {k : Exponent} (hk : k ∈ ({a,b,c,d} : Finset Exponent))
    {x y : Exponent} (hx : V x = 0) (he : x+y=k) : x = 0 ∨ y = 0 := by
  have hw : V k = 0 ∧ k 4 + k 5 = 1 := by
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl|rfl <;> norm_num [kernel_iff,a,b,c,d,indexOf]
  simp [kernel_iff,Finsupp.ext_iff,Fin.forall_fin_succ] at hw hx he ⊢
  grind (splits := 20)

theorem no_extra : NoExceptional v rowMap 4 := by
  intro t hr ht
  have h := congrFun hr 3
  simp [relation,v,Fin.sum_univ_succ] at h
  have hh : 0 ≤ t 6 := ht.1 6 (by decide)
  omega

theorem complementary : a+b = m ∧ c+d = m := by
  simp [Finsupp.ext_iff,Fin.forall_fin_succ,a,b,c,d,m,indexOf]

theorem same_components :
    coordinate .trueMap v rowMap 4 = coordinate .naive v rowMap 4 :=
  no_exceptional_coordinate no_extra

theorem negative_true :
    coeff (AS.forward rowMap 4 m) (logMirror .trueMap v rowMap 4) = -4 ∧
    coeff (AS.forward rowMap 4 m) (mirror .trueMap v rowMap 4) = -4 := by
  rw [← no_exceptional_log no_extra,← no_exceptional_map no_extra,
    AS.extend_coeff,AS.extend_coeff]
  exact negative.2.2

theorem negative_coordinate (c : Chart) :
    coordinate c v rowMap 4 (asInt m + Pi.single 4 1) = -4 := by
  have h : coordinate .naive v rowMap 4 (asInt m + Pi.single 4 1) = -4 := by
    rw [coordinate,add_sub_cancel_right,← decode_naive rowMap 4,restore_at]
    exact negative.2.2.2
  cases c
  · exact h
  rwa [same_components]

end MirrorPeriods.BS

module

public import MirrorPeriods.TrianglesExtra.EulerProduct
public import MirrorPeriods.Triangles.Growth

/-!
# Coding an admissible pair using three short partitions
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.Bounds

variable {L R : Multiset ℕ} {a b n : ℕ}

theorem card_cost (h : Positive L) : L.card ≤ L.sum := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons i L ih =>
    have hp := h i (mem_cons.mpr (Or.inl rfl))
    have hs := ih h.tail
    rw [card_cons, sum_cons]
    omega

def pack (n : ℕ) (L : Multiset ℕ) (h : Positive L) (hl : L.sum ≤ n) : Packet n (n+1) :=
  fun i => ⟨L.count (i.val+1), Nat.lt_succ_of_le ((count_le_card _ _).trans ((card_cost h).trans hl))⟩

theorem weight_pack (h : Positive L) (hl : L.sum ≤ n) : weight (pack n L h hl) = L.sum := by
  have ht : L.toFinset ⊆ Finset.Ico 1 (n+1) := by
    intro i hi
    have h₁ := Multiset.mem_toFinset.mp hi
    exact Finset.mem_Ico.mpr ⟨h i h₁,Nat.lt_succ_of_le ((Multiset.le_sum_of_mem h₁).trans hl)⟩
  rw [Finset.sum_multiset_count L, Finset.sum_subset ht]
  · rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    rw [← Fin.sum_univ_eq_sum_range]
    simp [weight, pack, smul_eq_mul, Nat.add_comm 1, Nat.mul_comm]
  · intro i _ hi
    simp [Multiset.count_eq_zero.mpr (show i ∉ L by simpa using hi)]

theorem pack_inj {h : Positive L} {hl : L.sum ≤ n} {k : Positive R} {hr : R.sum ≤ n}
    (he : pack n L h hl = pack n R k hr) : L = R := by
  apply Multiset.ext.mpr
  intro i
  by_cases hp : 0 < i ∧ i ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    exact congrArg Fin.val (congrFun he ⟨j, by omega⟩)
  have hx : i ∉ L := fun u => hp ⟨h i u, (le_sum_of_mem u).trans hl⟩
  have hy : i ∉ R := fun u => hp ⟨k i u, (le_sum_of_mem u).trans hr⟩
  rw [count_eq_zero.mpr hx, count_eq_zero.mpr hy]

def join (a : ℕ) (S T : Multiset ℕ) (k : ℕ) :=
  S + (T.map (a - ·)) + Multiset.replicate k a

theorem join_inj (ha : 0 < a) {S T : Multiset ℕ} {k l : ℕ}
    (h : (join a S T k).sum = (join a S T l).sum) : join a S T k = join a S T l := by
  simp only [join, sum_add, sum_replicate, smul_eq_mul, Nat.add_left_cancel_iff] at h
  rw [Nat.eq_of_mul_eq_mul_right ha h]

theorem shorten (hp : Positive L) (hb : largest L ≤ a) :
    ∃ S T k, Positive S ∧ Positive T ∧ L = join a S T k ∧
      (a:ℤ)*((S.sum:ℤ)+T.sum) ≤ 2*((a:ℤ)*L.sum - squares L) := by
  induction L using Multiset.induction_on with
  | empty =>
    refine ⟨0,0,0,?_⟩
    simp [Positive,join]
  | cons i L ih =>
    rw [largest_cons,max_le_iff] at hb
    obtain ⟨S,T,k,hs,ht,he,hc⟩ := ih hp.tail hb.2
    rw [squares_cons,sum_cons, Nat.cast_add]
    by_cases hi : i = a
    · subst i
      refine ⟨S,T,k+1,hs,ht,?_,?_⟩
      · simp [he, join, replicate_succ]
      nlinarith
    have hpi := hp i (mem_cons.mpr (Or.inl rfl))
    by_cases hu : 2*i ≤ a
    · refine ⟨i ::ₘ S,T,k,?_,ht,?_,?_⟩
      · intro j hj
        exact (mem_cons.mp hj).elim (fun h => h.symm ▸ hpi) (hs j)
      · simp [he,join]
      rw [sum_cons,Nat.cast_add]
      nlinarith only [hc, mul_nonneg (show (0:ℤ) ≤ i by omega) (show (0:ℤ) ≤ a - 2*i by omega)]
    refine ⟨S,(a-i) ::ₘ T,k,hs,?_,?_,?_⟩
    · intro j hj
      exact (mem_cons.mp hj).elim (fun h => by omega) (ht j)
    · simp [he,join,Nat.sub_sub_self hb.1]
    rw [sum_cons,Nat.cast_add,Nat.cast_sub hb.1]
    nlinarith only [hc, mul_nonneg (show (0:ℤ) ≤ a-i by omega) (show (0:ℤ) ≤ 2*i-a by omega)]

theorem colors (ha : 0 < a) (z : Pairs a b) :
    ∃ S T k, Positive S ∧ Positive T ∧ z.val.2.parts = join a S T k ∧ S.sum+T.sum ≤ 2*a := by
  obtain ⟨S,T,k,hs,ht,he,hc⟩ := shorten (fun _ hi => z.val.2.parts_pos hi) z.property.second
  refine ⟨S,T,k,hs,ht,he,?_⟩
  rw [z.val.2.parts_sum] at hc
  have hu := squares_le z.val.1.parts
  rw [z.val.1.parts_sum] at hu
  have hv := z.property.energy
  have hr : (a:ℤ)*((S.sum:ℤ)+T.sum) ≤ (a:ℤ)*(2*a) := by nlinarith only [hc,hu,hv]
  exact_mod_cast le_of_mul_le_mul_left hr (show (0:ℤ) < a by omega)

theorem exponential_upper (ha : 0 < a) (b : ℕ) :
    (count a b : ℝ) ≤ Real.exp ((3+3*zetaTwo)*Real.sqrt a) := by
  classical
  choose S T k h using colors (b := b) ha
  have h₁ (z : Pairs a b) : z.val.1.parts.sum ≤ 2*a := by rw [z.val.1.parts_sum]; omega
  have hS (z : Pairs a b) : (S z).sum ≤ 2*a := (Nat.le_add_right _ _).trans (h z).2.2.2
  have hT (z : Pairs a b) : (T z).sum ≤ 2*a := (Nat.le_add_left _ _).trans (h z).2.2.2
  let e : Pairs a b → Triple (2*a) (2*a+1) := fun z =>
    ⟨pack _ z.val.1.parts (fun _ hi => z.val.1.parts_pos hi) (h₁ z),
     pack _ (S z) (h z).1 (hS z), pack _ (T z) (h z).2.1 (hT z)⟩
  refine injection_bound e ?_ ?_ ha
  · intro x y he
    simp only [e, Prod.mk.injEq] at he
    have hx := pack_inj he.1
    have hs := pack_inj he.2.1
    have ht := pack_inj he.2.2
    apply Pairs.ext hx
    rw [(h x).2.2.1, (h y).2.2.1, hs, ht]
    apply join_inj ha
    rw [← (h y).2.2.1, ← hs, ← ht, ← (h x).2.2.1, x.val.2.parts_sum, y.val.2.parts_sum]
  intro x
  simp only [mass,e,weight_pack,weight_pack (fun _ hi => x.val.1.parts_pos hi) (h₁ x),x.val.1.parts_sum]
  have hu := (h x).2.2.2
  omega

open Real Asymptotics Filter

theorem full_le (a b : ℕ) : fullCount a b ≤ count a b := by
  classical
  exact Fintype.card_le_of_injective (fun z : Full a b => z.val) Subtype.val_injective

theorem choose_h (ha : 2304 ≤ a) :
    ∃ h : ℕ, 3 ≤ h ∧ 64*h^2 ≤ a ∧ √(a:ℝ) ≤ 16*((h-2 : ℕ):ℝ) := by
  let h := a.sqrt / 8
  have hh : 48 ≤ a.sqrt := Nat.le_sqrt.mpr ha
  have hb : 6 ≤ h := by dsimp [h]; omega
  refine ⟨h,by omega,?_,?_⟩
  · have ht : 8*h ≤ a.sqrt := by dsimp [h]; omega
    nlinarith only [Nat.mul_le_mul ht ht, Nat.sqrt_le a]
  have ht : a.sqrt + 1 ≤ 16*(h-2) := by dsimp [h]; omega
  have hc : a ≤ (16*(h-2))^2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt a).le.trans (Nat.mul_le_mul ht ht)
  have hcr : (a:ℝ) ≤ (16*((h-2:ℕ):ℝ))^2 := by exact_mod_cast hc
  exact (sqrt_le_sqrt hcr).trans_eq (sqrt_sq (by positivity))

theorem log_count_upper (ha : 0 < a) (b : ℕ) :
    log (count a b : ℝ) ≤ (3+3*zetaTwo)*√(a:ℝ) := by
  by_cases h : count a b = 0
  · rw [h,Nat.cast_zero,log_zero]
    exact mul_nonneg (by have := zetaTwo_nonneg; positivity) (sqrt_nonneg _)
  exact (log_le_log (by positivity) (exponential_upper ha b)).trans_eq (log_exp _)

theorem log_count_lower (ha : 2304 ≤ a) :
    √(a:ℝ) ≤ (16/log 2)*log (count a (2*a+1):ℝ) := by
  obtain ⟨h,hh,hc,ht⟩ := choose_h ha
  have hk := (exponential_lower hh hc).trans (full_le _ _)
  have he : (2:ℝ)^(h-2) ≤ (count a (2*a+1) : ℝ) := by exact_mod_cast hk
  have hv := log_le_log (by positivity) he
  rw [log_pow] at hv
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ht.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  exact (mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hv (by norm_num))

/-- The logarithmic order on the primitive family (a, 2a+1). -/
theorem log_count_theta :
    (fun a : ℕ => log (count a (2*a+1):ℝ)) =Θ[atTop] (fun a : ℕ => √(a:ℝ)) := by
  constructor
  · refine isBigO_iff.mpr ⟨3+3*zetaTwo,?_⟩
    filter_upwards [eventually_ge_atTop 1] with a ha
    simpa only [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
      using log_count_upper ha (2*a+1)
  refine isBigO_iff.mpr ⟨16/log 2,?_⟩
  filter_upwards [eventually_ge_atTop 2304] with a ha
  simpa only [Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),abs_of_nonneg (sqrt_nonneg _)]
    using log_count_lower ha

end MirrorPeriods.Triangles.Bounds

/-
Model ID: GPT-6 (exact ID unavailable)
Rank-one degenerations in each matrix, with independently variable
amplitudes. Positive order in Heads denotes pole order.
-/
import Standard

noncomputable section
namespace BKN.Five.Standard
open Filter Topology Matrix
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

def t (n : ℕ) : Fˣ := uniformizer ^ n

def Heads (f : ℕ → F) (d : ℤ) (a : F) : Prop :=
  Tendsto (fun n => (t n : F)^d * f n) atTop (𝓝 a)

lemma t_zero : Tendsto (fun n => (t n : F)) atTop (𝓝 0) := by
  have h : ‖(uniformizer:F)‖ = (5:ℝ)⁻¹ := by
    simpa only [uniformizer,Units.val_mk0,Nat.cast_ofNat] using Padic.norm_p (p := 5)
  simpa only [t,Units.val_pow_eq_pow_val] using
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (uniformizer:F)) (h ▸ by norm_num)

lemma t_pow_zero {d : ℤ} (hd : 0 < d) :
    Tendsto (fun n => (t n : F)^d) atTop (𝓝 0) := by
  simpa only [← zpow_natCast, Int.toNat_of_nonneg hd.le,zero_zpow _ hd.ne'] using
    t_zero.pow d.toNat

namespace Heads
variable {f g : ℕ → F} {d e : ℤ} {a b : F}

lemma const (a : F) : Heads (fun _ => a) 0 a := by
  simpa only [Heads,zpow_zero,one_mul] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))

lemma unique (h : Heads f d a) (h' : Heads f d b) : a = b :=
  tendsto_nhds_unique h h'

lemma sum (h : Heads f d a) (k : Heads g d b) : Heads (fun n => f n + g n) d (a+b) := by
  simpa only [Heads,mul_add] using (Filter.Tendsto.add h k)

lemma product (h : Heads f d a) (k : Heads g e b) :
    Heads (fun n => f n * g n) (d+e) (a*b) := by
  refine (Filter.Tendsto.mul h k).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [zpow_add₀ (t n).ne_zero]
  ac_rfl

lemma last (h : Heads f d a) (b : F) :
    Heads (fun n => f n * b) d (a*b) := by
  simpa only [add_zero] using h.product (const b)

lemma first (h : Heads f d a) (b : F) :
    Heads (fun n => b * f n) d (b*a) := by
  simpa only [zero_add] using (const b).product h

lemma power (h : Heads f d a) (i : ℕ) :
    Heads (fun n => (f n)^i) (d*i) (a^i) := by
  simpa only [Heads,zpow_mul,zpow_natCast,mul_pow] using Filter.Tendsto.pow h i

lemma raise (h : Heads f d a) (hd : d < e) : Heads f e 0 := by
  have q := (t_pow_zero (sub_pos.mpr hd)).mul h
  rw [zero_mul] at q
  refine q.congr' (Eventually.of_forall fun n => ?_)
  simp only [← mul_assoc,← zpow_add₀ (t n).ne_zero,sub_add_cancel]

lemma bounded (h : Heads f d a) (hd : d ≤ 0) : ∃ b, Heads f 0 b :=
  (lt_or_eq_of_le hd).elim (fun hl => ⟨0,h.raise hl⟩) (fun eq => ⟨a,eq ▸ h⟩)

end Heads

def flow (a : Fˣ) (d : ℤ) (n : ℕ) : Fˣ := a * t n ^ (-d)

lemma flow_power (a : Fˣ) (d k : ℤ) :
    Heads (fun n => (flow a d n : F)^k) (d*k) ((a:F)^k) := by
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  simp only [flow,Units.val_mul,Units.val_zpow_eq_zpow_val,mul_zpow,← zpow_mul,neg_mul]
  rw [mul_left_comm,←zpow_add₀ (t n).ne_zero,add_neg_cancel,zpow_zero,mul_one]

lemma flow_head (a : Fˣ) (d : ℤ) :
    Heads (fun n => (flow a d n : F)) d a := by
  simpa only [mul_one,zpow_one] using flow_power a d 1

lemma flow_inv (a : Fˣ) (d : ℤ) :
    Heads (fun n => (flow a d n : F)⁻¹) (-d) (a:F)⁻¹ := by
  simpa only [mul_neg_one,zpow_neg_one] using flow_power a d (-1)

def matrix (m : Fˣ) (x y : F) : SL :=
  ⟨!![(m:F), (m:F)*y; (m:F)*x, (m:F)*x*y+(m:F)⁻¹], by
    rw [det_fin_two_of]
    rw [mul_add,mul_inv_cancel₀ m.ne_zero]
    ring⟩

def move (a : Triple) (d : ℤ) (n : ℕ) := matrix (flow a.1 d n) a.2.1 a.2.2

def coefficient (a : Triple) : Idx → F
  | (0,0) => a.1
  | (0,1) => (a.1:F)*a.2.2
  | (1,0) => (a.1:F)*a.2.1
  | (1,1) => (a.1:F)*a.2.1*a.2.2

lemma move_head (a : Triple) {d : ℤ} (hd : 0 < d) :
    ∀ i : Idx, Heads (fun n => move a d n i.1 i.2) d (coefficient a i)
  | (0,0) => flow_head a.1 d
  | (0,1) => (flow_head a.1 d).last _
  | (1,0) => (flow_head a.1 d).last _
  | (1,1) => by
    simpa only [add_zero] using
      (((flow_head a.1 d).last (a.2.1:F)).last (a.2.2:F)).sum
        ((flow_inv a.1 d).raise (show -d < d from by omega))

lemma Quad.eval_coeff (e : Quad) (a : Triple) :
    e.eval (coefficient a) = e.lead a := by
  simp only [eval,lead,len,coefficient,pow_add,mul_pow]
  ring

lemma Quad.head (e : Quad) (a : Triple) {d : ℤ} (hd : 0 < d) :
    Heads (fun n => e.eval (fun i => move a d n i.1 i.2)) (d * e.len) (e.lead a) := by
  rw [← eval_coeff]
  simp only [len,Nat.cast_add,mul_add]
  exact ((((move_head a hd (0,0)).power e.a).product
    ((move_head a hd (0,1)).power e.b)).product
      ((move_head a hd (1,0)).power e.c)).product
        ((move_head a hd (1,1)).power e.d)

/-- Rates for which all five blocks have bounded coordinates. -/
structure Rate where
  r : ℤ
  p : ℤ
  q : ℤ
  hp : 0 < p
  hq : 0 < q
  hab : 2*p + q ≤ 2*r

namespace Rate

variable (D : Rate)

def curve (a : Amplitude) (n : ℕ) : G :=
  (flow a.1 (-D.r) n, move a.2.1 D.p n, move a.2.2 D.q n)

def weight (i : StdTerm) : ℤ :=
  -D.r * i.val.1 + D.p * i.val.2.1.len + D.q * i.val.2.2.len

lemma head (i : StdTerm) (a : Amplitude) :
    Heads (fun n => value i (D.curve a n)) (D.weight i) (leading i a) := by
  simp only [value,atom,raw,ofG,curve,Units.val_zpow_eq_zpow_val]
  exact ((flow_power a.1 (-D.r) i.val.1).product
    (i.val.2.1.head a.2.1 D.hp)).product (i.val.2.2.head a.2.2 D.hq)

lemma coefficient_bounded (a : Amplitude) (u : Space → F) (h : BaseCoordinate u) :
    ∃ b, Heads (fun n => u (project (D.curve a n))) 0 b := by
  have z := flow_head a.1 (-D.r)
  have X := move_head a.2.1 D.hp
  have Y := move_head a.2.2 D.hq
  have h₁ := D.hab
  have h₂ := D.hq
  have h₃ := D.hp
  cases h with
  | z => exact z.bounded (by omega)
  | a i => exact (z.product (X i)).bounded (by omega)
  | b j => exact ((z.power 2).product (Y j)).bounded (by omega)
  | ab i j => exact (((z.power 2).product (X i)).product (Y j)).bounded (by omega)
  | aab i j k =>
    exact ((((z.power 2).product (X i)).product (X j)).product (Y k)).bounded (by omega)

lemma generated_bounded (a : Amplitude) {u : Space → F} (h : Generated BaseCoordinate u) :
    ∃ b, Heads (fun n => u (project (D.curve a n))) 0 b := by
  induction h with
  | coord h => exact D.coefficient_bounded a _ h
  | const c => exact ⟨c,Heads.const c⟩
  | add _ _ s t => exact s.elim fun x hx => t.elim fun y hy => ⟨x+y,hx.sum hy⟩
  | mul _ _ s t => exact s.elim fun x hx => t.elim fun y hy => ⟨x*y,hx.product hy⟩

lemma Heads_sum {I : Type} (s : Finset I) (f : I → ℕ → F) (a : I → F) (d : ℤ)
    (h : ∀ i ∈ s, Heads (f i) d (a i)) :
    Heads (fun n => ∑ i ∈ s, f i n) d (∑ i ∈ s, a i) := by
  simpa only [Heads,Finset.mul_sum] using
    (tendsto_finset_sum (f := fun i n => (t n : F)^d * f i n) (a := a) s h)

lemma integral_no_pole {f : G → F} (h : IntegralOverBase f)
    (a : Amplitude) {d : ℤ} (hd : 0 < d) {x : F}
    (hx : Heads (fun i => f (D.curve a i)) d x) : x = 0 := by
  obtain ⟨n,u,hu,he⟩ := h
  let v (j : Fin (n+1)) (i : ℕ) := u j (project (D.curve a i)) * f (D.curve a i) ^ j.val
  have hv (j : Fin (n+1)) : Heads (v j) (d * ↑(n+1 : ℕ)) 0 :=
    (D.generated_bounded a (hu j)).elim fun _ q =>
      (q.product (hx.power j.val)).raise ((zero_add _).trans_lt
        (mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr j.isLt) hd))
  have full := (hx.power (n+1)).sum
    (Heads_sum Finset.univ v (fun _ => 0) _ (fun j _ => hv j))
  simp only [v,he,Finset.sum_const_zero,add_zero] at full
  have bad : x^(n+1) = 0 :=
    full.unique (by simp only [Heads,mul_zero,tendsto_const_nhds])
  exact Classical.byContradiction fun hn => pow_ne_zero _ hn bad

/-- Nonzero leading terms at a maximal weight can be separated by
varying the seven amplitudes simultaneously. -/
theorem witness {c : StdTerm →₀ F} {u : G → F}
    (hc : u = ∑ i ∈ c.support, c i • value i)
    {j : StdTerm} (hj : j ∈ c.support)
    (hm : ∀ i ∈ c.support, D.weight i ≤ D.weight j) :
    ∃ a : Amplitude, ∃ x : F, x ≠ 0 ∧
      Heads (fun n => u (D.curve a n)) (D.weight j) x := by
  let b (i : StdTerm) := if D.weight i = D.weight j then c i else 0
  have nz : (∑ i ∈ c.support, b i • (leading i : Amplitude → F)) ≠ 0 :=
    fun h => Finsupp.mem_support_iff.mp hj
      (by simpa [b] using (linearIndependent_iff'.mp leading_independent c.support b h j hj))
  obtain ⟨a,ha⟩ := Function.ne_iff.mp nz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at ha
  refine ⟨a,_,ha,?_⟩
  simp only [hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Heads_sum _ (fun i n => c i * value i (D.curve a n)) _ _ (fun i hi => ?_)
  have h := (D.head i a).first (c i)
  rcases (hm i hi).lt_or_eq with hlt|heq
  · simpa only [b,if_neg hlt.ne,zero_mul] using h.raise hlt
  · simpa only [b,heq,if_true] using h

theorem nonpositive {u : G → F} (hu : IntegralOverBase u)
    {c : StdTerm →₀ F} (hc : u = ∑ i ∈ c.support, c i • value i)
    (i) (hi : i ∈ c.support) : D.weight i ≤ 0 := by
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image c.support D.weight ⟨i,hi⟩
  obtain ⟨a,x,hx,h⟩ := D.witness hc hj hm
  exact (hm _ hi).trans (le_of_not_gt fun ht =>
    hx (D.integral_no_pole hu a ht h))

/-- The same leading-coefficient argument also detects functions
vanishing on every rational group point, regardless of the sign
of the largest weight. -/
theorem detect (D : Rate) {c : StdTerm →₀ F}
    (hc : (0 : G → F) = ∑ i ∈ c.support, c i • value i) : c = 0 := by
  by_contra hn
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image c.support D.weight
    (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨a,x,hx,h⟩ := D.witness hc hj hm
  exact hx (h.unique (by simp only [Heads,Pi.zero_apply,mul_zero,tendsto_const_nhds]))

/-- Positive rates approaching the two extremal directions enforce
both independent degree bounds. -/
theorem degrees (i : StdTerm) (h : ∀ D : Rate, D.weight i ≤ 0) :
    (i.val.2.1.len : ℤ) ≤ i.val.1 ∧ 2*(i.val.2.2.len : ℤ) ≤ i.val.1 := by
  let k := i.val.1
  let p := |k|+1
  have hp : 0 < p := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hk : i.val.1 < p := (le_abs_self k).trans_lt (lt_add_one (|k|))
  have L := h ⟨p+1,p,1,hp,one_pos,by omega⟩
  have H := h ⟨p+1,1,2*p,one_pos,by omega,by omega⟩
  simp only [weight] at L H
  constructor
  all_goals by_contra! hn
  all_goals have hh := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hn) hp.le
  all_goals linarith [Int.natCast_nonneg (i.val.2.1.len), Int.natCast_nonneg (i.val.2.2.len)]

end Rate

def Quad.indices (e : Quad) : List Idx :=
  List.replicate e.a (0,0) ++ List.replicate e.b (0,1) ++
  List.replicate e.c (1,0) ++ List.replicate e.d (1,1)

lemma Quad.length_indices (e : Quad) : e.indices.length = e.len := by
  simp only [indices,len,List.length_append,List.length_replicate]

lemma Quad.expand (e : Quad) (x : Idx → F) :
    (e.indices.map x).prod = e.eval x := by
  simp only [indices,eval,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]

lemma value_in_cone (i : StdTerm) (h : ∀ D : Rate, D.weight i ≤ 0) :
    value i ∈ HY.Coords := by
  have hm := Rate.degrees i h
  have hn : 0 ≤ i.val.1 := by omega
  refine ⟨i.val.1.toNat,i.val.2.1.indices,i.val.2.2.indices,?_,?_⟩
  · rw [HY.dual_iff,Bounds.dual,Quad.length_indices,Quad.length_indices]
    omega
  funext g
  simp only [value,atom,raw,ofG,HY.entry,Quad.expand,Units.val_zpow_eq_zpow_val,
    ← zpow_natCast,Int.toNat_of_nonneg hn]

/-- The displayed five blocks are already normal. -/
theorem normal_eq : normalRing = projectedRing := by
  apply le_antisymm
  rotate_left
  · exact fun v hv => (integralClosure projectedRing regularRing).algebraMap_mem
      (⟨v,hv⟩ : projectedRing)
  intro v hv
  obtain ⟨c,hc⟩ := decompose v.property
  have hm := (normalRing_iff v).mp hv
  rw [← HY.cone_eq]
  change Generated HY.Coords v.val
  rw [hc]
  simp only [show (∑ i ∈ c.support, c i • value i) =
    fun g => ∑ i ∈ c.support, c i * value i g from
      funext fun _ => by simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]

  exact Generated.sum _ (fun i g => c i * value i g) (fun i => by
    by_cases hi : i ∈ c.support
    · exact (Generated.const _).mul (Generated.coord
        (value_in_cone i (fun D => D.nonpositive hm hc i hi)))
    · simpa only [Finsupp.notMem_support_iff.mp hi,zero_mul] using
        (Generated.const (S := HY.Coords) 0))

attribute [local instance] regularDomain

theorem projected_closed : IsIntegrallyClosed projectedRing := by
  haveI := projectedFraction
  haveI := normalization
  apply (isIntegrallyClosed_iff (FractionRing regularRing)).mpr
  intro x h
  obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A := ↥normalRing)).mp h
  exact ⟨⟨y.val, normal_eq ▸ y.property⟩,hy⟩

theorem block_closed : IsIntegrallyClosed HY.blockRing := by
  exact (congrArg (fun A : Subalgebra F regularRing => IsIntegrallyClosed ↥A)
    HY.block_eq).mpr projected_closed

attribute [local instance] Sample.comm Sample.alg

/-- The coordinate functions on the actual rational group detect
polynomial identities over every coefficient algebra. -/
theorem dense_zero {a : All} (ha : a ∈ algebra) (h : restrict a = 0) : a = 0 := by
  obtain ⟨c,rfl⟩ := expansion ha
  simp only [map_sum,map_smul,restrict_atom] at h
  have hz := Rate.detect ⟨2,1,2,by decide,by decide,by decide⟩ (c := c) h.symm
  simp [hz]

theorem rational_dense {a b : All} (ha : a ∈ algebra) (hb : b ∈ algebra)
    (h : ∀ g : G, a (sample g) = b (sample g)) : ∀ s : Sample, a s = b s :=
  congrFun (sub_eq_zero.mp (dense_zero (algebra.sub_mem ha hb)
    ((map_sub restrict a b).trans (sub_eq_zero.mpr (funext h)))))

end BKN.Five.Standard

#print axioms BKN.Five.Standard.normal_eq
#print axioms BKN.Five.Standard.block_closed
#print axioms BKN.Five.Standard.rational_dense

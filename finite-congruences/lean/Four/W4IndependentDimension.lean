import Four.W4IndependentMap

/-! # Dimensions of the ordinary and enlarged solution spaces

We identify each kernel by free coordinates. For all 240 columns
there are five, then two. When double columns are suppressed,
there are three, then one. -/
noncomputable section
namespace Four.WeightFour.Projection
open LinearMap Module
variable {K : Type*} [Field K]

def Determined (K : Type*) [Field K] : Prop :=
  ∀ x : ℕ → K, Holds x → x 187 = 0 → x 190 = 0 → x 192 = 0 → x 239 = 0 → x 240 = 0 →
    ∀ i ∈ Finset.Icc 1 240, x i = 0

private lemma sixteen (h2 : (2:K) ≠ 0) : (16 : K) ≠ 0 := by
  rw [show (16 : K) = 2^4 by norm_num]
  exact pow_ne_zero _ h2

private lemma nine (h3 : (3:K) ≠ 0) : (9 : K) ≠ 0 := by
  rw [show (9 : K) = 3^2 by norm_num]
  exact pow_ne_zero _ h3

theorem holds_sub {x y : ℕ → K} (hx : Holds x) (hy : Holds y) :
    Holds (fun i => x i - y i) := by
  intro r hr
  simp only [sub_eq_add_neg, ← neg_one_mul (y _), evalRow_add, evalRow_mul, hx r hr, hy r hr,
    mul_zero, add_zero]

theorem extra_determined (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (det : Determined K)
    {x : ℕ → K} (hx : Holds x) (he : Extra x) (hc : x 192 = 0) (hf : x 240 = 0) :
    ∀ i ∈ Finset.Icc 1 240, x i = 0 := by
  let D := x 239 / 16
  let y := model (x 187) (x 190) 0 D 0
  have hd : 16 * D = x 239 := mul_div_cancel₀ _ (sixteen h2)
  have hz : ∀ i ∈ Finset.Icc 1 240, x i - y i = 0 :=
    det _ (holds_sub hx (holds_model _ _ _ _ _))
      (by simp only [y, model187, sub_self]) (by simp only [y, model190, sub_self])
      (by simp only [y, model192, hc, sub_self]) (by simp only [y, model239, hd, sub_self])
      (by simp only [y, model240, hf, mul_zero, sub_self])
  unfold Extra at he
  rw [sub_eq_zero.mp (hz 232 (by decide)), sub_eq_zero.mp (hz 167 (by decide)),
    sub_eq_zero.mp (hz 165 (by decide)), hc, hf] at he
  simp only [y, model232, model167, model165] at he
  have h36 : (36 : K) ≠ 0 := by
    rw [show (36 : K) = 2^2 * 9 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ h2) (nine h3)
  have h72 : (72 : K) ≠ 0 := by
    rw [show (72 : K) = 2*36 by norm_num]
    exact mul_ne_zero h2 h36
  have hd' : D = 0 := (mul_eq_zero_iff_left h72).mp (by linear_combination -he.1)
  have hb : x 190 = 0 := (mul_eq_zero_iff_left h36).mp (by linear_combination he.2.1)
  have ha : x 187 = 0 := by
    rw [hd', hb] at he
    exact (mul_eq_zero_iff_left h72).mp (by linear_combination -he.2.2)
  exact det x hx ha hb hc (by rw [← hd, hd', mul_zero]) hf

private def five (K : Type*) [Field K] :
    ker (system K 240 false) →ₗ[K] (K × K × K × K × K) where
  toFun x := (col x.1 187, col x.1 190, col x.1 192, col x.1 239, col x.1 240)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem five_bijective (h2 : (2:K) ≠ 0) (det : Determined K) :
    Function.Bijective (five K) := by
  constructor
  · rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    change (col x.1 187, col x.1 190, col x.1 192, col x.1 239, col x.1 240) =
      ((0,0,0,0,0) : K × K × K × K × K) at hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨ha,hb,hc,hd,he⟩ := hx
    have hh := ((system_ker x.1 false).mp x.2).1
    exact Subtype.ext (col_zero x.1 (det _ hh ha hb hc hd he))
  · rintro ⟨a,b,c,d,e⟩
    let y := model a b c (d/16) (e/16)
    have h : cut 240 y ∈ ker (system K 240 false) :=
      system_cut y false (holds_model _ _ _ _ _) (by simp) (fun i hi hi' => by omega)
    refine ⟨⟨cut 240 y,h⟩, ?_⟩
    simp only [five, LinearMap.coe_mk, AddHom.coe_mk]
    simp (disch := decide) only [col_cut, y, model187, model190, model192, model239, model240,
      mul_div_cancel₀ _ (sixteen h2)]

private def three (K : Type*) [Field K] :
    ker (system K 192 false) →ₗ[K] (K × K × K) where
  toFun x := (col x.1 187, col x.1 190, col x.1 192)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem three_bijective (det : Determined K) :
    Function.Bijective (three K) := by
  constructor
  · rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    change (col x.1 187, col x.1 190, col x.1 192) = ((0,0,0) : K × K × K) at hx
    simp only [Prod.mk.injEq] at hx
    obtain ⟨ha,hb,hc⟩ := hx
    have hh := ((system_ker x.1 false).mp x.2).1
    have hh' := det _ hh ha hb hc (col_large _ (by decide)) (col_large _ (by decide))
    refine Subtype.ext (col_zero x.1 (fun i hi => hh' i ?_))
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (by decide)⟩
  · rintro ⟨a,b,c⟩
    let y := model a b c 0 0
    have h : cut 192 y ∈ ker (system K 192 false) :=
      system_cut y false (holds_model _ _ _ _ _) (by simp) (fun _ => model_tail _ _ _)
    refine ⟨⟨cut 192 y,h⟩, ?_⟩
    simp (disch := decide) only [three, LinearMap.coe_mk, AddHom.coe_mk,
      col_cut, y, model187, model190, model192]

private def twoFree (K : Type*) [Field K] :
    ker (system K 240 true) →ₗ[K] (K × K) where
  toFun x := (col x.1 192, col x.1 240)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem twoFree_bijective (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (det : Determined K) : Function.Bijective (twoFree K) := by
  constructor
  · rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    change (col x.1 192, col x.1 240) = ((0,0) : K × K) at hx
    obtain ⟨hc,he⟩ := Prod.mk.inj hx
    obtain ⟨hh,hh'⟩ := (system_ker x.1 true).mp x.2
    exact Subtype.ext (col_zero x.1 (extra_determined h2 h3 det hh (hh' rfl) hc he))
  · rintro ⟨u,v⟩
    let c := u/9
    let e := v/16/9
    let y := model (-6*c - 168*e) (-c - 8*e) (9*c) (-3*e) (9*e)
    have h : cut 240 y ∈ ker (system K 240 true) :=
      system_cut y true (holds_model _ _ _ _ _) (fun _ => model_extra _ _) (fun i hi hi' => by omega)
    refine ⟨⟨cut 240 y,h⟩, ?_⟩
    simp (disch := decide) only [twoFree, LinearMap.coe_mk, AddHom.coe_mk,
      col_cut, y, model192, model240, c, e, mul_div_cancel₀ _ (nine h3), mul_div_cancel₀ _ (sixteen h2)]

private def oneFree (K : Type*) [Field K] : ker (system K 192 true) →ₗ[K] K where
  toFun x := col x.1 192
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem oneFree_bijective (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0)
    (det : Determined K) : Function.Bijective (oneFree K) := by
  constructor
  · rw [← ker_eq_bot, ker_eq_bot']
    intro x hx
    change col x.1 192 = 0 at hx
    obtain ⟨hh,hh'⟩ := (system_ker x.1 true).mp x.2
    have hz := extra_determined h2 h3 det hh (hh' rfl) hx (col_large _ (by decide))
    refine Subtype.ext (col_zero x.1 (fun i hi => hz i ?_))
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (by decide)⟩
  · intro u
    let c := u/9
    let y := model (-6*c) (-c) (9*c) 0 0
    have he : Extra y := by
      simpa only [mul_zero, sub_zero, y] using model_extra c 0
    have h : cut 192 y ∈ ker (system K 192 true) :=
      system_cut y true (holds_model _ _ _ _ _) (fun _ => he) (fun _ => model_tail _ _ _)
    refine ⟨⟨cut 192 y,h⟩, ?_⟩
    simp (disch := decide) only [oneFree, LinearMap.coe_mk, AddHom.coe_mk,
      col_cut, y, model192, c, mul_div_cancel₀ _ (nine h3)]

/-- The ranks for the comparison of the ordinary system with its enlargement
by just the three stated relations. The 192-column ranks are triple ranks.
Subtracting these from the corresponding 240-column ranks counts the
independent rows in the double block after eliminating all triples. -/
theorem dimensions (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (det : Determined K) :
    systemRank K 240 false = 235 ∧ systemRank K 240 true = 238 ∧
    systemRank K 192 false = 189 ∧ systemRank K 192 true = 191 := by
  have h₁ := rank_plus_nullity K 240 false
  have h₂ := rank_plus_nullity K 240 true
  have h₃ := rank_plus_nullity K 192 false
  have h₄ := rank_plus_nullity K 192 true
  rw [(LinearEquiv.ofBijective (five K) (five_bijective h2 det)).finrank_eq] at h₁
  rw [(LinearEquiv.ofBijective (twoFree K) (twoFree_bijective h2 h3 det)).finrank_eq] at h₂
  rw [(LinearEquiv.ofBijective (three K) (three_bijective det)).finrank_eq] at h₃
  rw [(LinearEquiv.ofBijective (oneFree K) (oneFree_bijective h2 h3 det)).finrank_eq] at h₄
  simp only [finrank_prod, finrank_self] at h₁ h₂ h₃ h₄
  omega

end Four.WeightFour.Projection
end

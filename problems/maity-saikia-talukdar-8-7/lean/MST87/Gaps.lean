import MST87.Stretch

/-!
We order parts *increasingly* and pad at the beginning with unmarked zeros.
The first occurrence of an equal part in this order is the last occurrence
in the usual decreasing order of Maity--Saikia--Talukdar. A true flag marks
an overlined part. Every non-overlined part has even gap from its predecessor,
where the first part is preceded by zero.
-/
namespace MST87.Gaps
noncomputable section
open PowerSeries Finset

abbrev Part := ℕ × Bool

def Allowed (p : ℕ) (x : Part) : Prop :=
  p ≤ x.1 ∧ (x.2 = true → p < x.1) ∧ (x.2 = false → (x.1-p)%2=0)

def Valid : ℕ → List Part → Prop
  | _, [] => True
  | p, x::xs => Allowed p x ∧ Valid x.1 xs

def weight : List Part → ℕ
  | [] => 0
  | x::xs => x.1 + weight xs

def Restricted (n : ℕ) (xs : List Part) : Prop :=
  xs.length=n ∧ weight xs=n ∧ Valid 0 xs

def choices (m : ℕ) : Finset Part :=
  if m=0 then {(m,false)} else
    if m%2=0 then {(m,false),(m,true)} else {(m,true)}

lemma mem_choices {m : ℕ} {x : Part} : x ∈ choices m ↔ x.1=m ∧ Allowed 0 x := by
  rcases x with ⟨k, _|_⟩ <;> unfold choices <;> split_ifs <;> simp [Allowed] <;> omega

def step (d n : ℕ) := if d ∣ n then choices (n/d) else ∅

lemma mem_step {m d : ℕ} {x : Part} (hd : 0<d) :
    x ∈ step d m ↔ d*x.1=m ∧ Allowed 0 x := by
  unfold step
  split_ifs with h
  · rw [mem_choices]
    constructor
    · rintro ⟨he,hx⟩
      exact ⟨he.symm ▸ Nat.mul_div_cancel' h,hx⟩
    · rintro ⟨he,hx⟩
      exact ⟨by rw [←he,Nat.mul_div_cancel_left _ hd], hx⟩
  · simp [show d*x.1≠m from fun he => h ⟨_,he.symm⟩]

def G : PS := mk fun n => #(choices n)

lemma coeff_G (n : ℕ) : coeff n G =
    if n=0 then 1 else if n%2=0 then 2 else 1 := by
  rw [G,coeff_mk,choices]
  split_ifs <;> simp

lemma G_clear : G * (1-X^2) = 1+X^1+X^2 := by
  ext n
  rw [mul_sub,mul_one,mul_comm G,map_sub,coeff_X_pow_mul',map_add,map_add,
    coeff_one,coeff_X_pow,coeff_X_pow,coeff_G,coeff_G]
  split_ifs <;> omega

def stepSeries (d : ℕ) : PS := mk fun n => #(step d n)

lemma step_clear (d : ℕ) (hd : 0<d) :
    stepSeries d * ((1-X^d)*(1-X^(2*d))) = 1-X^(3*d) := by
  have h : stepSeries d = stretch d hd G := by
    ext n
    by_cases e : d ∣ n <;> simp [e,stepSeries,step,coeff_stretch,G]
  rw [h,show 2*d=d*2 by omega,show 3*d=d*3 by omega,pow_mul,pow_mul]
  have he := congrArg (stretch d hd) G_clear
  rw [map_mul,map_sub,map_one,map_pow,map_add,map_add,map_one,map_pow,
    map_pow,stretch_X,pow_one] at he
  linear_combination (1-X^d)*he

def Z : ℕ → PS
  | 0 => 1
  | N+1 => stepSeries (N+1) * Z N

lemma Z_clear (N : ℕ) : Z N * (f N 1 * f N 2) = f N 3 := by
  induction N with
  | zero => simp [Z,f]
  | succ N ih =>
    have he := step_clear (N+1) (by omega)
    simp only [Z,f,prod_range_succ,one_mul] at ih ⊢
    rw [←ih,←he]
    ring

lemma Z_eq (N : ℕ) : Z N = T N := by
  have hf : f N 1 * f N 2 ≠ 0 := by
    intro h
    have he := congrArg constantCoeff h
    simp [f,map_prod] at he
  exact mul_right_cancel₀ hf ((Z_clear N).trans (T_clear N).symm)

def combine (p : Part × List Part) : List Part := p.1 :: p.2

lemma combine_inj : Function.Injective combine := by
  rintro ⟨x,xs⟩ ⟨y,ys⟩ h
  simpa [combine] using h

def U : ℕ → ℕ → Finset (List Part)
  | 0, n => if n=0 then {[]} else ∅
  | N+1, n => (antidiagonal n).biUnion fun p =>
      (step (N+1) p.1 ×ˢ U N p.2).image combine

lemma mem_image {d k : ℕ} (hd : 0<d) {A : Finset (List Part)}
    {x : Part} {xs : List Part} :
    x::xs ∈ (step d k ×ˢ A).image combine ↔
      d*x.1=k ∧ Allowed 0 x ∧ xs∈A := by
  change combine (x,xs) ∈ _ ↔ _
  simp only [Finset.mem_image,combine_inj.eq_iff,exists_eq_right,mem_product,mem_step hd]
  exact and_assoc

lemma mem_U {N n : ℕ} {x : Part} {xs : List Part} :
    x::xs ∈ U (N+1) n ↔
      Allowed 0 x ∧ ∃ m, xs ∈ U N m ∧ (N+1)*x.1 + m=n := by
  rw [U,mem_biUnion]
  constructor
  · rintro ⟨⟨i,m⟩,hi,he⟩
    obtain ⟨h,ha,hx⟩ := (mem_image (by omega)).mp he
    exact ⟨ha,m,hx, by rw [h]; exact mem_antidiagonal.mp hi⟩
  · rintro ⟨ha,m,hx,he⟩
    exact ⟨((N+1)*x.1,m),mem_antidiagonal.mpr he,(mem_image (by omega)).mpr ⟨rfl,ha,hx⟩⟩


lemma card_U (N n : ℕ) : (#(U N n):ℤ)=coeff n (Z N) := by
  induction N generalizing n with
  | zero =>
    rw [U,Z,coeff_one]
    split_ifs <;> simp
  | succ N ih =>
    rw [U,Z,card_biUnion,Nat.cast_sum,coeff_mul]
    · refine sum_congr rfl fun p _ => ?_
      rw [card_image_of_injective _ combine_inj,card_product,Nat.cast_mul,
        ih,stepSeries,coeff_mk]
    · intro i hi j hj he
      apply disjoint_left.mpr
      intro xs hx hy
      obtain ⟨⟨x,ys⟩,_,rfl⟩ := Finset.mem_image.mp hx
      have e := (mem_image (d:=N+1) (by omega)).mp hy
      have f := (mem_image (d:=N+1) (by omega)).mp hx
      have a := mem_antidiagonal.mp hi
      have b := mem_antidiagonal.mp hj
      exact he (Prod.ext (by omega) (by omega))

def decode : ℕ → List Part → List Part
  | _, [] => []
  | p, x::xs => (p+x.1,x.2)::decode (p+x.1) xs

def encode : ℕ → List Part → List Part
  | _, [] => []
  | p, x::xs => (x.1-p,x.2)::encode x.1 xs

lemma encode_decode (xs : List Part) (p : ℕ) : encode p (decode p xs) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [decode,encode,ih]

lemma decode_encode {xs : List Part} {p : ℕ} (h : Valid p xs) :
    decode p (encode p xs) = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hle := h.1.1
    simp [encode,decode,Nat.add_sub_of_le hle,ih h.2]

lemma allowed_gap (x : Part) (p : ℕ) : Allowed p (p+x.1,x.2) ↔ Allowed 0 x := by
  simp [Allowed]

lemma decode_lower (xs : List Part) (p : ℕ) :
    (decode p xs).length * p ≤ weight (decode p xs) := by
  induction xs generalizing p with
  | nil => simp [decode,weight]
  | cons x xs ih =>
    have h := ih (p+x.1)
    rw [Nat.mul_add] at h
    rw [decode,List.length_cons,weight,Nat.succ_mul]
    omega

lemma memU_iff (N n : ℕ) (xs : List Part) (p : ℕ) :
    xs ∈ U N n ↔ (decode p xs).length=N ∧ weight (decode p xs)=n+N*p ∧
      Valid p (decode p xs) := by
  induction N generalizing n xs p with
  | zero =>
    cases xs <;> by_cases hn : n=0 <;> simp [U,hn,decode,weight,Valid,eq_comm]
  | succ N ih =>
    cases xs with
    | nil => simp [decode,U,combine]
    | cons x xs =>
      rw [mem_U,decode,List.length_cons,Nat.succ.injEq,weight,Valid,allowed_gap]
      simp only [ih _ xs (p+x.1)]
      simp only [Nat.succ_mul, Nat.mul_add]
      constructor
      · rintro ⟨ha,m,⟨hl,hw,hv⟩,he⟩
        exact ⟨hl, by omega, ha,hv⟩
      · rintro ⟨hl,he,ha,hv⟩
        have h := decode_lower xs (p+x.1)
        rw [hl,Nat.mul_add] at h
        exact ⟨ha, n-(N*x.1+x.1),⟨hl,by omega,hv⟩,by omega⟩

/-- All overpartitions with restricted odd differences of weight n,
    in increasing order and zero padded to exactly n entries. -/
def partitions (n : ℕ) : Finset (List Part) := (U n n).image (decode 0)

theorem mem_partitions (n : ℕ) (xs : List Part) :
    xs ∈ partitions n ↔ Restricted n xs := by
  rw [partitions,Finset.mem_image]
  constructor
  · rintro ⟨ys,hy,rfl⟩
    simpa only [Restricted,mul_zero,add_zero] using (memU_iff n n ys 0).mp hy
  · intro h
    have he := decode_encode h.2.2
    exact ⟨encode 0 xs,(memU_iff n n _ 0).mpr (by rw [he,mul_zero,add_zero]; exact h),he⟩

theorem count (n : ℕ) : (#(partitions n):ℤ) = t n := by
  have hinj : Function.Injective (decode 0) :=
    Function.LeftInverse.injective (g:=encode 0) (fun x => encode_decode x 0)
  rw [partitions,card_image_of_injective _ hinj, card_U,Z_eq,t]


theorem restricted_set (n : ℕ) :
    {xs : List Part | Restricted n xs} = ↑(partitions n) :=
  Set.ext fun xs => (mem_partitions n xs).symm

theorem restricted_finite (n : ℕ) : {xs : List Part | Restricted n xs}.Finite := by
  rw [restricted_set]
  exact (partitions n).finite_toSet

/-- The cardinality of the original set of allowed overpartitions equals
    the coefficient function. This is equation (1.2) coefficient by coefficient. -/
theorem restricted_count (n : ℕ) :
    ({xs : List Part | Restricted n xs}.ncard : ℤ) = t n := by
  rw [restricted_set,Set.ncard_coe_finset,count]

end
end MST87.Gaps

module

public import MirrorPeriods.TrianglesExtra.Profiles

/-!
# Duality of prefix sums and required orders on every layer
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

variable {n m u v : V} {f g : LP} {a b i j : ℤ} {h : LP} {p c d : ℤ} {q t : ℤ}
variable {L R : Multiset ℕ} {k l x y : ℕ}

@[simp] theorem needs_nil (k : ℕ) : needs 0 k = 0 := by
  simp [needs]

@[simp] theorem needs_cons (x k : ℕ) (L : Multiset ℕ) :
    needs (x ::ₘ L) k = (x-k) + needs L k := by
  simp [needs]

@[simp] theorem needs_zero (L : Multiset ℕ) : needs L 0 = L.sum := by
  simp [needs]

theorem needs_attach (x k : ℕ) (L : Multiset ℕ) :
    needs (attachPart x L) k = (x-k) + needs L k := by
  by_cases h : x = 0
  · simp [h,attachPart]
  simp [attachPart,h]

theorem needs_rest (hl : Positive L) (k : ℕ) :
    needs L k = (largest L-k) + needs (rest L) k := by
  simpa only [attach_rest hl] using needs_attach (largest L) k (rest L)

theorem needs_max (h : largest L ≤ k) : needs L k = 0 := by
  induction L using Multiset.induction_on
  · simp
  case cons x L ih =>
    rw [largest_cons] at h
    rw [needs_cons,ih (by omega)]
    omega

theorem topSum_bound (hl : Positive L) (x k : ℕ) :
    topSum L k ≤ (k:ℤ) * x + needs L x := by
  induction k generalizing L
  · simpa only [topSum_zero,Nat.cast_zero,zero_mul,zero_add] using Int.natCast_nonneg (needs L x)
  case succ k ih =>
    have h := ih (rest_pos hl)
    rw [topSum,Nat.cast_succ,add_mul,one_mul,needs_rest hl]
    omega

theorem topSum_sharp (hl : Positive L) (x : ℕ) :
    ∃ k : ℕ, topSum L k = (k:ℤ) * x + needs L x := by
  induction L using Multiset.strongInductionOn
  case _ L ih =>
    by_cases h : largest L ≤ x
    · exact ⟨0,by simp [needs_max h]⟩
    have he : L ≠ 0 := fun hi => by simp [hi] at h
    have hs : rest L < L := erase_lt.mpr (largest_mem (hl.sum_pos he))
    obtain ⟨k,hk⟩ := ih _ hs (rest_pos hl)
    refine ⟨k+1,?_⟩
    rw [topSum,Nat.cast_succ,add_mul,one_mul,needs_rest hl,hk]
    omega

def Conditions (n : V) (a : ℤ) (L : Multiset ℕ) (g : LP) : Prop :=
  ∀ i : ℕ, Vanish n (needs L i) (cut n (a+i) g)

theorem Conditions.jet (h : Conditions n a L g) (ha : low n a g) (hl : Positive L)
    (k : ℕ) : Jet n k (k*a + topSum L k) g := by
  intro j
  by_cases hj : j < a
  · rw [ha _ hj]; exact Vanish.zero _ _
  let i := (j-a).toNat
  have he : j = a+i := by unfold i; omega
  rw [he]
  apply (h i).mono
  have hb := topSum_bound hl i k
  rw [mul_add]
  omega

theorem conditions_of_jet (hl : Positive L)
    (h : ∀ k : ℕ, 0 < k → Jet n k (k*a + topSum L k) g) : Conditions n a L g := by
  intro i
  obtain ⟨k,hk⟩ := topSum_sharp hl i
  rcases Nat.eq_zero_or_pos k with h₀|h₀
  · rw [h₀,topSum_zero,Nat.cast_zero,zero_mul,zero_add] at hk
    exact Vanish.nonpos hk.ge _ _
  apply (h k h₀ _).mono
  rw [hk,mul_add]
  omega

theorem Profile.conditions (hl : Profile n f L) (hn : Prim n) : Conditions n (H n f) L f := by
  apply conditions_of_jet hl.pos
  intro k hk
  rw [← hl.eq k hk]
  exact jet_G hn _ _

theorem Profile.transfer_bounds (hl : Profile n f L) (hn : Prim n) (hg : g ≠ 0)
    (ha : low n (H n f) g) (h : Conditions n (H n f) L g) (q : ℤ) (hq : 0 < q) :
    G n q f ≤ G n q g := by
  lift q to ℕ using hq.le
  rw [hl.eq q (by omega),le_G hn hg]
  exact h.jet ha hl.pos q

def Test (f g : LP) : Prop :=
  ∀ n, Prim n → low n (H n f) g ∧ Conditions n (H n f) (parts n f) g

theorem StrictPath.test (hf : StrictPath f) : Test f f := by
  exact fun _ hn => ⟨low_H _ _,(hf.profile hn).conditions hn⟩

theorem Test.dominates (h : Test f g) (hf : StrictPath f) (hg : g ≠ 0) : Dominates f g := by
  refine ⟨hf.ne,hg,fun n hn => (le_H hg).mpr (h n hn).1,?_⟩
  intro n hn
  exact (hf.profile hn).transfer_bounds hn hg (h n hn).1 (h n hn).2

theorem StrictPath.unique_test (hf : StrictPath f) (h : Test f g) : ∃ z : ℂ, g = z • f := by
  by_cases hg : g = 0
  · exact ⟨0,by simp [hg]⟩
  exact hf.rigidity (h.dominates hf hg)

theorem Test.smul (h : Test f g) (z : ℂ) : Test f (z • g) := by
  intro n hn
  constructor
  · intro i hi; rw [map_smul,(h n hn).1 i hi,smul_zero]
  intro i
  rw [map_smul]
  obtain ⟨k,hk⟩ := (h n hn).2 i
  exact ⟨z • k,by rw [hk,mul_smul_comm]⟩

theorem StrictPath.test_iff (hf : StrictPath f) : Test f g ↔ ∃ z : ℂ, g = z • f := by
  refine ⟨hf.unique_test,?_⟩
  rintro ⟨z,rfl⟩
  exact hf.test.smul z

def Envelope (n : V) (f : LP) (j e : ℤ) : Prop :=
  (∃ p, G n p f - p*j = e) ∧ ∀ p, G n p f - p*j ≤ e

theorem Envelope.order {e : ℤ} (h : Envelope n f j e) (hj : cut n j f ≠ 0) :
    e ≤ ord n (cut n j f) := by
  obtain ⟨p,hp⟩ := h.1
  have hs := G_le p hj
  omega

theorem Envelope.move {e : ℤ} (hs : Envelope n f j e) (hn : Prim n) (hf : f ≠ 0)
    (h : Move n c p f g) : Envelope n g j (e + c + p*j) := by
  constructor
  · obtain ⟨r,hr⟩ := hs.1
    refine ⟨r-p,?_⟩
    rw [h.G_eq hn hf,sub_add_cancel,← hr]
    ring
  intro q
  rw [h.G_eq hn hf]
  linarith only [hs.2 (q+p)]

theorem Profile.lower (hl : Profile n f L) (hn : Prim n) (hf : f ≠ 0) (hs : ¬bin n ∣ f)
    (hi : H n f + x = j) : (∃ k : ℕ, G n k f - k*j = needs L x) ∧
      ∀ k : ℕ, G n k f - k*j ≤ needs L x := by
  constructor
  · obtain ⟨k,hk⟩ := topSum_sharp hl.pos x
    refine ⟨k,?_⟩
    rw [hl.all hn hf hs,← hi,hk]
    ring
  intro k
  rw [hl.all hn hf hs,← hi,mul_add]
  have h := topSum_bound hl.pos x k
  omega

theorem Profile.envelope (hl : Profile n f L) (hr : Profile (-n) f R)
    (hn : Prim n) (hf : f ≠ 0) (hs : ¬bin n ∣ f)
    (hx : H n f + x = j) (hy : H (-n) f + y = -j) :
    Envelope n f j ((needs L x : ℤ) + needs R y) := by
  obtain ⟨⟨r,hr₁⟩,hr₂⟩ := hr.lower hn.neg hf (not_flip hs) hy
  obtain ⟨⟨l,hl₁⟩,hl₂⟩ := hl.lower hn hf hs hx
  constructor
  · have hw := hl.bounds hr hn hf hs
    unfold width at hw
    by_cases hs' : largest R ≤ y
    · exact ⟨l, by rw [hl₁,needs_max hs',Nat.cast_zero,add_zero]⟩
    rw [G_opposite hn hf,mul_neg] at hr₁
    exact ⟨-(r:ℤ),by rw [neg_mul,hr₁,needs_max (show largest L ≤ x by omega),Nat.cast_zero,zero_add]⟩
  intro p
  by_cases hp : p < 0
  · specialize hr₂ (-p).toNat
    rw [G_opposite hn hf,Int.toNat_of_nonneg (by omega),neg_neg,neg_mul_neg] at hr₂
    omega
  specialize hl₂ p.toNat
  rw [Int.toNat_of_nonneg (by omega)] at hl₂
  omega

end MirrorPeriods.Triangles.ZM

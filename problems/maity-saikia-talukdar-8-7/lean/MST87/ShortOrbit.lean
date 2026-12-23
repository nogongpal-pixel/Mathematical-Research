import MST87.Compare
import MST87.Orbit

/-!
A short auxiliary problem. The statements here concern F₁¹⁴ F₃³ modulo 4,
not a claim that all coefficients of the original series were computed.
-/
namespace MST87
open PowerSeries
noncomputable section

def ShortSelected (b : ℕ) : Prop := b = 18 ∨ b = 32 ∨ b = 39
def ShortOrbit (w t i : ℕ) : Prop :=
  i < 49 ∧ ∃ u : ℕ, Nat.Coprime u 1176 ∧
    i = (t * u^2 + (u^2 - 1) / 24 * w) % 49

theorem small_square {u : ℕ} (h : Nat.Coprime u 1176) :
    u^2%168 = 1 ∨ u^2%168 = 25 ∨ u^2%168 = 121 :=
  have h' : Nat.Coprime u 168 := h.of_dvd_right (by decide)
  square_class (h'.pow_right 3 |>.of_dvd_right (by decide))

private lemma small_sq_step {i x : ℕ} (h : i < 49)
    (hx : x%168 = 1 ∨ x%168 = 25 ∨ x%168 = 121)
    (e : i = (18*x+(x-1)/24*23)%49) : ShortSelected i := by
  unfold ShortSelected
  omega

theorem short_orbit (i : ℕ) : ShortOrbit 23 18 i ↔ ShortSelected i := by
  constructor
  · rintro ⟨h,u,hu,e⟩
    exact small_sq_step h (small_square hu) e
  · rintro (rfl|rfl|rfl)
    · exact ⟨by decide,1,by decide,by decide⟩
    · exact ⟨by decide,5,by decide,by decide⟩
    · exact ⟨by decide,11,by decide,by decide⟩

theorem short_offsets (B : ℕ) :
    Residue B ↔ ∃ i, ShortSelected i ∧ B = 72*i+69 := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨18,.inl rfl,rfl⟩
    · exact ⟨32,.inr (.inl rfl),rfl⟩
    · exact ⟨39,.inr (.inr rfl),rfl⟩
  · rintro ⟨i,h,rfl⟩
    unfold ShortSelected at h
    unfold Residue
    omega

theorem short_degree (n i : ℕ) (hn : n ≤ 22) (hi : ShortSelected i) : 49*n+i ≤ 1117 := by
  unfold ShortSelected at hi
  omega

/-- Specialization of the hypotheses of Radu's criterion to positive products
at M=3, m=49, N=21. The auxiliary exponents are zero. -/
def SmallData (a b t : ℕ) : Prop :=
  t < 49 ∧ Nat.gcd (49^2-1) 24 = 24 ∧ 49 ∣ 21^2 ∧ 3 ∣ 49*21 ∧
    24 ∣ 24*21*(a*49*21+b*343) ∧ 8 ∣ 24*21*(a+b) ∧
    24*49 ∣ 24*(24*t+(a+3*b))*21

def ShortBound (a b i n : ℕ) : Prop :=
  24*49*n+(a+3*b)+24*i ≤ 49*(a+b)*32

theorem short_data : SmallData 14 3 18 := by unfold SmallData; decide

theorem short_bound (n : ℕ) : ShortBound 14 3 18 n ↔ n ≤ 22 := by
  unfold ShortBound
  omega

def ShortInitial : Prop := ∀ i, ShortSelected i → ∀ n, n ≤ 22 →
    coeff (49*n+i) smallForm ≡ 0 [ZMOD 4]
def ShortAll : Prop := ∀ i, ShortSelected i → ∀ n : ℕ,
    coeff (49*n+i) smallForm ≡ 0 [ZMOD 4]

/-- This theorem from the literature is an external hypothesis. -/
def ShortCriterion : Prop :=
  ∀ a b t i u : ℕ, SmallData a b t → 0 < u →
    ShortOrbit (a+3*b) t i → (∀ j, ShortOrbit (a+3*b) t j → i ≤ j) →
    (∀ j, ShortOrbit (a+3*b) t j → ∀ n, ShortBound a b i n →
      coeff (49*n+j) (F 1^a * F 3^b) ≡ 0 [ZMOD (u : ℤ)]) →
    ∀ j, ShortOrbit (a+3*b) t j → ∀ n : ℕ,
      coeff (49*n+j) (F 1^a * F 3^b) ≡ 0 [ZMOD (u : ℤ)]

theorem short_extend (r : ShortCriterion) (h : ShortInitial) : ShortAll := by
  have m : ∀ i, ShortOrbit 23 18 i → 18 ≤ i := by
    intro i hi
    have hs := (short_orbit i).mp hi
    unfold ShortSelected at hs
    omega
  exact fun i hi n => r 14 3 18 18 4 short_data (by decide)
    ((short_orbit 18).mpr (Or.inl rfl)) m
    (fun j hj k hk => h j ((short_orbit j).mp hj) k ((short_bound k).mp hk))
    i ((short_orbit i).mpr hi) n

end
end MST87

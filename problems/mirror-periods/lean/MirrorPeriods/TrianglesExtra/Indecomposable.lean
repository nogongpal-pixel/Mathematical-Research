module

public import MirrorPeriods.TrianglesExtra.Shape

/-!
# Irreducibility of every Laurent polynomial with a primitive triangular polygon
-/

@[expose] public section
noncomputable section
open Multiset
namespace MirrorPeriods.Triangles.ZM

def reach (a b : ℕ) (f : LP) := -H (hyp a b) f - (a:ℤ)*H ex f - (b:ℤ)*H ey f

variable {n m u v : V} {f g h : LP} {a b k l x y : ℕ} {L R : Multiset ℕ} {c p : ℤ}

theorem singleton_support (hs : ∀ v ∈ f.coeff.support, v = u) :
    f = (algebraMap ℂ LP) (f.coeff u) * mon u := by
  rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  apply ext_coeff
  intro v
  by_cases h : v = u
  · simp [h,mon_coeff]
  have hz : f.coeff v = 0 := not_ne_iff.mp fun hh => h (hs v (Finsupp.mem_support_iff.mpr hh))
  simp [mon_coeff,Ne.symm h,hz]

theorem unit_of_widths (hf : f ≠ 0) (hx : width ex f = 0) (hy : width ey f = 0) : IsUnit f := by
  obtain ⟨u,hu,_⟩ := H_mem ex hf
  have hs (v : V) (hv : v ∈ f.coeff.support) : v = u := by
    ext
    · simpa using ((level_of_width hx) _ hv).trans ((level_of_width hx) _ hu).symm
    simpa using ((level_of_width hy) _ hv).trans ((level_of_width hy) _ hu).symm
  rw [singleton_support hs]
  exact ((isUnit_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)).map _).mul (mon_unit _)

theorem reach_mul (a b : ℕ) (hf : f ≠ 0) (hg : g ≠ 0) :
    reach a b (f*g) = reach a b f + reach a b g := by
  simp only [reach,H_mul _ hf hg]
  ring

theorem reach_x (a b : ℕ) (hf : f ≠ 0) : (a:ℤ)*width ex f ≤ reach a b f := by
  obtain ⟨v,hv,he⟩ := H_mem (-ex) hf
  have h := H_le (hyp a b) hv
  rw [height_hyp] at h
  rw [neg_height,ex_height] at he
  have hy := H_le ey hv
  rw [ey_height] at hy
  rw [reach,width,← he]
  linarith only [h,mul_le_mul_of_nonneg_left hy (Int.natCast_nonneg b)]

theorem reach_y (a b : ℕ) (hf : f ≠ 0) : (b:ℤ)*width ey f ≤ reach a b f := by
  obtain ⟨v,hv,he⟩ := H_mem (-ey) hf
  have h := H_le (hyp a b) hv
  rw [height_hyp] at h
  rw [neg_height,ey_height] at he
  have hx := H_le ex hv
  rw [ex_height] at hx
  rw [reach,width,← he]
  linarith only [h,mul_le_mul_of_nonneg_left hx (Int.natCast_nonneg a)]

theorem Triangle.reach_eq (h : Triangle a b f) (s : Sides a b) :
    reach a b f = (a:ℤ)*b := by
  simp [reach,h.Hd s,h.Hx s,h.Hy s]

theorem Triangle.ratio (h : Triangle a b (f*g)) (s : Sides a b) :
    (a:ℤ)*width ex f = (b:ℤ)*width ey f := by
  have hf := left_ne_zero_of_mul h.ne
  have hg := right_ne_zero_of_mul h.ne
  have hx := h.Wx s
  have hy := h.Wy s
  have hd := h.reach_eq s
  rw [width_mul _ hf hg] at hx hy
  rw [reach_mul _ _ hf hg] at hd
  linarith only [congrArg ((a:ℤ)*·) hx,congrArg ((b:ℤ)*·) hy,hd,
    reach_x a b hf,reach_y a b hf,reach_x a b hg,reach_y a b hg]

theorem Triangle.full_factor (h : Triangle a b (f*g)) (s : Sides a b)
    (hf : ¬IsUnit f) : (b:ℤ) ≤ width ex f := by
  have hx := width_nonneg ex f
  have hy := width_nonneg ey f
  have hr := h.ratio s
  let i := (width ex f).toNat
  let j := (width ey f).toNat
  have he : width ex f = (i:ℤ) := by unfold i; omega
  have he' : width ey f = (j:ℤ) := by unfold j; omega
  rw [he,he'] at hr
  have hr' : a*i = b*j := by exact_mod_cast hr
  have hd := s.coprime.symm.dvd_of_dvd_mul_left (show b ∣ a*i from ⟨j,hr'⟩)
  by_cases hi : i = 0
  · have hj : j = 0 := (mul_eq_zero.mp (by simpa [hi] using hr'.symm : b*j = 0)).resolve_left s.right.ne'
    exact (hf (unit_of_widths (left_ne_zero_of_mul h.ne) (by omega) (by omega))).elim
  rw [he]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd

theorem Triangle.irreducible (h : Triangle a b f) (s : Sides a b) : Irreducible f := by
  refine ⟨h.not_unit s,?_⟩
  rintro g k rfl
  by_cases hg : IsUnit g
  · exact Or.inl hg
  right
  by_contra hk
  have h₁ := h.full_factor s hg
  have h₂ := (show Triangle a b (k*g) by rwa [mul_comm]).full_factor s hk
  have hx := h.Wx s
  rw [width_mul _ (left_ne_zero_of_mul h.ne) (right_ne_zero_of_mul h.ne)] at hx
  have := s.bpos
  omega

theorem Triangle.path (h : Triangle a b f) (s : Sides a b) (hm : ZeroMutable f) :
    StrictPath f := by
  exact (zero_iff_path (h.irreducible s)).mp hm

end MirrorPeriods.Triangles.ZM

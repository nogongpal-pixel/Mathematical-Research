module

public import MirrorPeriods.Walk.Affine

/-!
# Maximizers after normalizing the height
-/

@[expose] public section
noncomputable section
open Finset
namespace MirrorPeriods.Walk

variable {n : ℕ}

abbrev Test := E →ₗ[ℝ] ℝ

def heightGap (b : Bits n) : ℝ := A b - (B b : ℝ)

def component (L : Test) (j : Fin 3) : ℝ := L (vec (dir j))

def heightScale (b : Bits n) (L : Test) : Test :=
  L + ((heightGap b - 1) * L (vec pin)) • LinearMap.proj (2 : Fin 3)

def score (b : Bits n) (L : Test) (t : Bool × Edge) : ℝ := heightScale b L (vertex b t)


theorem heightGap_pos (b : Bits n) : 0 < heightGap b :=
  sub_pos.mpr (by exact_mod_cast B_lt_A b)

theorem scale_pin (b : Bits n) (L : Test) : heightScale b L (vec pin) =
    heightGap b * L (vec pin) := by
  have hp : vec pin 2 = 1 := by simp [vec,pin]
  simp only [heightScale, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, hp, smul_eq_mul]
  ring

theorem heightScale_onto (b : Bits n) : Function.Surjective (heightScale b) := by
  intro L
  let d := L (vec pin) / heightGap b
  let F : Test := L + (d - L (vec pin)) • LinearMap.proj (2 : Fin 3)
  have hp : vec pin 2 = 1 := by simp [vec,pin]
  have he : F (vec pin) = d := by simp [F,hp]
  have hd : heightGap b * d = L (vec pin) := mul_div_cancel₀ _ (heightGap_pos b).ne'
  refine ⟨F, ?_⟩
  refine LinearMap.ext fun x => ?_
  simp only [heightScale, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, he]
  simp only [F, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  linear_combination x 2 * hd

theorem scale_dir (b : Bits n) (L : Test) (j : Fin 3) :
    heightScale b L (vec (dir j)) = component L j := by
  simp [heightScale,component,vec,dir]

theorem upper_score (b : Bits n) (L : Test) (e : Edge) :
    score b L (true,e) = heightGap b * L (vec pin) +
      A b * component L e.val.1 - B b * component L e.val.2 := by
  simp [score, vertex, corner, scale_pin, scale_dir]

theorem lower_score (b : Bits n) (L : Test) (e : Edge) :
    score b L (false,e) = -score b L (true,e) := by
  simp [score, vertex]

def Peak (L : Test) (e : Edge) : Prop :=
  ∀ j, component L e.val.2 ≤ component L j ∧ component L j ≤ component L e.val.1

theorem peak_exists (L : Test) : ∃ e, Peak L e := by
  obtain ⟨j,_,hj⟩ := univ.exists_max_image (component L) univ_nonempty
  obtain ⟨k,_,hk⟩ := univ.exists_min_image (component L) univ_nonempty
  by_cases h : j = k
  · subst k
    obtain ⟨i,hi⟩ := exists_ne j
    exact ⟨⟨(i,j),hi⟩,fun m => ⟨hk m (mem_univ _),
      (hj m (mem_univ _)).trans (hk i (mem_univ _))⟩⟩
  exact ⟨⟨(j,k),h⟩, fun m => ⟨hk m (mem_univ _), hj m (mem_univ _)⟩⟩

def flipEdge (e : Edge) : Edge := ⟨e.val.swap,e.property.symm⟩

theorem peak_flip {L : Test} {e : Edge} (h : Peak L e) : Peak (-L) (flipEdge e) := by
  intro j
  simpa [component,flipEdge] using (h j).symm

theorem reverse_score (b : Bits n) (L : Test) (e : Edge) :
    score b L (false,e) = score b (-L) (true,e) := by
  rw [lower_score,upper_score,upper_score]
  simp only [component,LinearMap.neg_apply]
  ring

theorem peak_score (b : Bits n) {L : Test} {e : Edge} (he : Peak L e) (f : Edge) :
    score b L (true,f) ≤ score b L (true,e) := by
  rw [upper_score,upper_score]
  exact sub_le_sub (add_le_add_right (mul_le_mul_of_nonneg_left (he _).2
    (by exact_mod_cast (A_pos b).le)) _) (mul_le_mul_of_nonneg_left (he _).1
      (by exact_mod_cast (B_pos b).le))

theorem score_peak (b : Bits n) {L : Test} {e : Edge}
    (he : ∀ f, score b L (true,f) ≤ score b L (true,e)) : Peak L e := by
  obtain ⟨g,hg⟩ := peak_exists L
  have ht := he g
  rw [upper_score,upper_score] at ht
  have ha : (0:ℝ) < A b := by exact_mod_cast A_pos b
  have hb : (0:ℝ) < B b := by exact_mod_cast B_pos b
  have h₁ := (hg e.val.1).2
  have h₂ := (hg e.val.2).1
  intro j
  constructor
  · by_contra! h
    linarith only [ht, mul_le_mul_of_nonneg_left h₁ ha.le,
      mul_lt_mul_of_pos_left (lt_of_le_of_lt (hg _).1 h) hb]
  by_contra! h
  linarith only [ht, mul_lt_mul_of_pos_left (lt_of_lt_of_le h (hg _).2) ha,
    mul_le_mul_of_nonneg_left h₂ hb.le]

theorem layer_gap (b : Bits n) (L : Test) (e : Edge) :
    score b L (true,e) - score b L (false,flipEdge e) =
      heightGap b * (2 * L (vec pin) + component L e.val.1 + component L e.val.2) := by
  rw [lower_score,upper_score,upper_score]
  simp only [heightGap,flipEdge,Prod.fst_swap,Prod.snd_swap]
  ring

def winners (b : Bits n) (L : Test) : Set (Bool × Edge) :=
  {t | ∀ s, score b L s ≤ score b L t}

theorem win_top (b : Bits n) (L : Test) (e : Edge) :
    (true,e) ∈ winners b L ↔ Peak L e ∧
      0 ≤ 2 * L (vec pin) + component L e.val.1 + component L e.val.2 := by
  have hh : score b L (false,flipEdge e) ≤ score b L (true,e) ↔
      0 ≤ 2 * L (vec pin) + component L e.val.1 + component L e.val.2 := by
    rw [← sub_nonneg,layer_gap,mul_nonneg_iff_of_pos_left (heightGap_pos b)]
  constructor
  · exact fun h => ⟨score_peak b (fun f => h (true,f)),hh.mp (h (false,flipEdge e))⟩
  rintro ⟨he,h⟩ ⟨_|_,f⟩
  · refine le_trans ?_ (hh.mpr h)
    rw [reverse_score,reverse_score]
    exact peak_score b (peak_flip he) f
  exact peak_score b he f

theorem win_bottom (b : Bits n) (L : Test) (e : Edge) :
    (false,e) ∈ winners b L ↔ (true,e) ∈ winners b (-L) := by
  change (∀ t, score b L t ≤ score b L (false,e)) ↔
    (∀ t, score b (-L) t ≤ score b (-L) (true,e))
  rw [reverse_score]
  constructor <;> rintro h ⟨_|_,f⟩
  · simpa only [reverse_score,neg_neg] using h (true,f)
  · simpa only [reverse_score] using h (false,f)
  · simpa only [reverse_score] using h (true,f)
  simpa only [reverse_score,neg_neg] using h (false,f)

/-- Equality of the labelled normal fans, including ties at non-generic directions. -/
theorem winners_eq (b : Bits n) {m : ℕ} (c : Bits m) (L : Test) :
    winners b L = winners c L := by
  ext ⟨s,e⟩
  cases s <;> simp only [win_bottom,win_top]

end MirrorPeriods.Walk


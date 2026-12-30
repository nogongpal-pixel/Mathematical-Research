import K3.Core
open Posture Finset Filter
open scoped NNReal
noncomputable section
namespace K3

/-! The coordinates of two squares, each folded along a diagonal, parameterize all
but two sites of the boundary grid without repetition. Refinement of the squares
gives a quantitative comparison between arbitrary grid sizes. -/
namespace Grid

abbrev Index (k : ℕ) := Bool × Fin k × Fin k

def fold (b : Bool) (k x y : ℕ) : Fin 4 → ℕ :=
  if b then ![y - x, x - y, x - (x - y), k - x - (y - x)]
  else ![x - (x + y - k), y - (x + y - k), k - (x + y), x + y - k]

variable {k m : ℕ}

theorem valid (b : Bool) (x y : Fin k) : fold b k x y ∈ sites (Fin 4) k := by
  apply mem_sites.mpr
  constructor
  · cases b <;> simp [fold, Fin.sum_univ_succ] <;> omega
  · cases b
    · exact if h : (x:ℕ)+y ≤ k then ⟨3, show (x:ℕ)+y-k = 0 from Nat.sub_eq_zero_of_le h⟩
      else ⟨2, show k-((x:ℕ)+y) = 0 from Nat.sub_eq_zero_of_le (le_of_not_ge h)⟩
    · exact if h : x ≤ y then ⟨1, show (x:ℕ)-y = 0 from Nat.sub_eq_zero_of_le h⟩
      else ⟨0, show (y:ℕ)-x = 0 from Nat.sub_eq_zero_of_le (le_of_not_ge h)⟩

def mark (u : Index k) : Point k := Site.mk _ (valid u.1 u.2.1 u.2.2)

theorem inj : Function.Injective (mark (k := k)) := by
  rintro ⟨b,x,y⟩ ⟨c,z,w⟩ h
  have ht := fun i => congrArg (fun p : Point k => p i) h
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  have h3 := ht 3
  cases b <;> cases c <;> simp [mark, fold, Fin.ext_iff] at h0 h1 h2 h3 ⊢
  all_goals omega

def refineIndex (k m : ℕ) : Index k × (Fin m × Fin m) ≃ Index (k*m) :=
  (Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl Bool)
      ((Equiv.prodProdProdComm _ _ _ _).trans
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)))

theorem refine_nat (u : Index k) (v : Fin m × Fin m) (i : Fin 4) :
    mark (refineIndex k m (u,v)) i ≤ m * mark u i + 2*m ∧
    m * mark u i ≤ mark (refineIndex k m (u,v)) i + 2*m := by
  rcases u with ⟨b,x,y⟩
  rcases v with ⟨z,w⟩
  change fold b (k * m) (z + m*x) (w + m*y) i ≤ m * fold b k x y i + 2*m ∧
    m * fold b k x y i ≤ fold b (k * m) (z + m*x) (w + m*y) i + 2*m
  cases b <;> fin_cases i <;> simp [fold, Nat.mul_sub, Nat.mul_add, Nat.mul_comm k m] <;> omega

theorem refine_dist [NeZero k] [NeZero m] (u : Index k) (v : Fin m × Fin m) :
    dist (coord (mark u)) (coord (mark (refineIndex k m (u,v)))) ≤ 2 / (k : ℝ) := by
  refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [Real.dist_eq, coord, coord, Nat.cast_mul, abs_sub_le_iff]
  have h : (mark (refineIndex k m (u,v)) i : ℝ) ≤ m * (mark u i : ℝ) + 2*(m:ℝ) ∧
      m * (mark u i : ℝ) ≤ (mark (refineIndex k m (u,v)) i : ℝ) + 2*(m:ℝ) := by
    exact_mod_cast refine_nat u v i
  constructor <;> field_simp
  all_goals linarith only [h.1, h.2]

variable {ι κ : Type} [Fintype ι] [Fintype κ] [Nonempty ι]

def avg (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

theorem avg_sub {f g : ι → ℝ} {B : ℝ} (h : ∀ i, |f i - g i| ≤ B) :
    |avg f - avg g| ≤ B := by
  have hc : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, avg, ← _root_.sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ B (fun i _ => h i)).trans_eq (by rw [nsmul_eq_mul, card_univ, mul_comm]))

theorem avg_const (x : ℝ) : avg (fun _ : ι => x) = x := by
  have hc : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

omit [Nonempty ι] in
theorem avg_fst [Nonempty κ] (f : ι → ℝ) : avg (fun u : ι × κ => f u.1) = avg f := by
  have hd : (0:ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  simp only [avg, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    Fintype.card_prod, Nat.cast_mul]
  rw [mul_comm (Fintype.card ι : ℝ), mul_div_mul_left _ _ hd.ne']

omit [Nonempty ι] in
theorem avg_comp (e : ι ≃ κ) (f : κ → ℝ) : avg (fun i => f (e i)) = avg f := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]

def squareMean (k : ℕ) (F : Ambient → ℝ) := avg fun i : Index k => F (coord (mark i))

variable {F : Ambient → ℝ} {L : ℝ≥0}

theorem square_refine (hF : LipschitzWith L F) (k m : ℕ) [NeZero k] [NeZero m] :
    |squareMean k F - squareMean (k*m) F| ≤ L * (2 / (k : ℝ)) := by
  rw [squareMean, squareMean, ← avg_fst (κ := Fin m × Fin m),
    ← avg_comp (refineIndex k m)]
  refine avg_sub fun i => ?_
  rw [← Real.dist_eq]
  exact (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (refine_dist i.1 i.2) L.coe_nonneg)

theorem diameter [NeZero k] (α β : Point k) : dist (coord α) (coord β) ≤ 1 := by
  have h (x : Point k) (i : Fin 4) : coord x i ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (NeZero.pos k))).mpr (Nat.cast_le.mpr (x.apply_le i))
  refine (dist_pi_le_iff zero_le_one).mpr fun i => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans (h α i),
    (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans (h β i)⟩

theorem mark_card (k : ℕ) [NeZero k] :
    (univ.image (mark (k := k)))ᶜ.card = 2 := by
  rw [card_compl, card_points, card_image_of_injective _ inj, card_univ]
  simp [Index, sq]

theorem dist_square (hF : LipschitzWith L F) [NeZero k] (α : Point k) :
    |F (coord α) - squareMean k F| ≤ L := by
  rw [squareMean, ← avg_const (ι := Index k) (F (coord α))]
  refine avg_sub fun i => ?_
  rw [← Real.dist_eq]
  exact (hF.dist_le_mul _ _).trans (mul_le_of_le_one_right L.coe_nonneg (diameter _ _))

theorem centered (k : ℕ) [NeZero k] (F : Ambient → ℝ) :
    ∑ α ∈ univ.image (mark (k := k)), (F (coord α) - squareMean k F) = 0 := by
  have hc : (0:ℝ) < Fintype.card (Index k) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_image inj.injOn, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    squareMean, avg, mul_div_cancel₀ _ hc.ne', sub_self]

theorem grid_square (hF : LipschitzWith L F) (k : ℕ) [NeZero k] :
    |gridMean k F - squareMean k F| ≤ L * (1 / (k : ℝ)) := by
  let s := univ.image (mark (k := k))
  let d := fun α : Point k => F (coord α) - squareMean k F
  have hsum : (∑ α, d α) = ∑ α ∈ sᶜ, d α := by
    rw [← sum_add_sum_compl s, show (∑ α ∈ s, d α) = 0 from centered _ _, zero_add]
  have err : |∑ α, d α| ≤ 2 * (L:ℝ) := by
    rw [hsum]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ (L:ℝ) (fun i _ => dist_square hF i)).trans_eq
        (by rw [nsmul_eq_mul, show sᶜ.card = 2 from mark_card k, Nat.cast_ofNat]))
  have hc : (0:ℝ) < Fintype.card (Point k) := Nat.cast_pos.mpr Fintype.card_pos
  have id : gridMean k F - squareMean k F = (∑ α, d α) / Fintype.card (Point k) := by
    unfold d gridMean
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ _ hc.ne']
  rw [id, abs_div, abs_of_pos hc]
  refine (div_le_div_of_nonneg_right err hc.le).trans ?_
  rw [mul_one_div, div_le_div_iff₀ hc (Nat.cast_pos.mpr (NeZero.pos k)), card_points]
  push_cast
  have he : (0:ℝ) ≤ 2 * (k:ℝ)^2 + 2 - 2 * (k:ℝ) := by
    linarith only [sq_nonneg ((k:ℝ)-1/2)]
  linarith only [mul_nonneg L.coe_nonneg he]

theorem grid_refine (hF : LipschitzWith L F) (k m : ℕ) [NeZero k] [NeZero m] :
    |gridMean k F - squareMean (k*m) F| ≤ (3 * L) * (1 / (k : ℝ)) :=
  (abs_sub_le _ (squareMean k F) _).trans
    ((add_le_add (grid_square hF k) (square_refine hF k m)).trans_eq (by ring))

end Grid

open Grid

/-- A uniform rate for test functions on the lattice boundary with the sup metric. -/
theorem gridMean_bound {F : Ambient → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (k m : ℕ) [NeZero k] [NeZero m] :
    |gridMean k F - gridMean m F| ≤
      (3 * L) * (1 / (k : ℝ)) + (3 * L) * (1 / (m : ℝ)) := by
  refine (abs_sub_le _ (squareMean (k*m) F) _).trans
    (add_le_add (grid_refine hF k m) ?_)
  rw [abs_sub_comm, Nat.mul_comm k m]
  exact grid_refine hF m k

theorem gridMean_uniform_lip (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → K ≤ m → ∀ F : Ambient → ℝ, LipschitzWith L F →
      |gridMean k F - gridMean m F| < ε := by
  have ht : Tendsto (fun n : ℕ => (3 * L) * (1 / (n : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * (L:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N+1, fun k m hk hm F hF => ?_⟩
  have : NeZero k := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  exact (gridMean_bound hF k m).trans_lt
    ((add_lt_add (hN k (by omega)) (hN m (by omega))).trans_eq (add_halves ε))

theorem gridMean_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → K ≤ m → ∀ F : Ambient → ℝ, LipschitzWith 2 F →
      |gridMean k F - gridMean m F| < ε :=
  gridMean_uniform_lip 2 hε

theorem gridMean_cauchy (F : Ambient → ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    CauchySeq (fun k => gridMean k F) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨K,hK⟩ := gridMean_uniform_lip L hε
  exact ⟨K, fun k hk m hm => by rw [Real.dist_eq]; exact hK k m hk hm F hF⟩

end K3

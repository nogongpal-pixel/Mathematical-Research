import QProof.CenterSymm
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open Polynomial Finset Module

namespace DK72.Sl
noncomputable section

abbrev Word := Finset ℕ
abbrev V := Word →₀ ℚ
abbrev EndV := V →ₗ[ℚ] V
def e (s : Word) : V := Finsupp.single s 1

def rank (s : Word) := ∑ i ∈ s, (i+1)


def change (i j : ℕ) (s : Word) := insert j (s.erase i)
def move (i j : ℕ) : EndV :=
  Finsupp.linearCombination ℚ fun s =>
    if i ∈ s ∧ j ∉ s then e (change i j s) else 0

@[simp] theorem move_e (i j : ℕ) (s : Word) :
    move i j (e s) = if i ∈ s ∧ j ∉ s then e (change i j s) else 0 := by
  simp only [move, e, Finsupp.linearCombination_single, one_smul]

theorem cross (i j : ℕ) (s : Word) (hne : i ≠ j) :
    change (j+1) j (change i (i+1) s) = change i (i+1) (change (j+1) j s) := by
  ext a
  simp only [change, mem_insert, mem_erase]
  grind

@[simp] theorem in_change {a i j : ℕ} {s : Word} :
    a ∈ change i j s ↔ a = j ∨ (a ≠ i ∧ a ∈ s) := by simp [change]

theorem off (i j : ℕ) (s : Word) (hne : i ≠ j) :
    move (j+1) j (move i (i+1) (e s)) = move i (i+1) (move (j+1) j (e s)) := by
  simp only [move_e, apply_ite, map_zero, in_change, cross i j s hne]
  grind

def bit (s : Word) (i : ℕ) : ℚ := if i ∈ s then 1 else 0

theorem diag (i : ℕ) (s : Word) :
    move (i+1) i (move i (i+1) (e s)) - move i (i+1) (move (i+1) i (e s)) =
      (bit s i - bit s (i+1)) • e s := by
  by_cases a : i ∈ s <;> by_cases b : i+1 ∈ s <;>
    simp [bit, change, a, b]

def w (N i : ℕ) : ℚ := i * ((N:ℚ) - i)

def U (N : ℕ) : EndV := ∑ i ∈ range N, w N (i+1) • move i (i+1)
def D (N : ℕ) : EndV := ∑ i ∈ range N, move (i+1) i

theorem commute (N i : ℕ) (hi : i ∈ range N) (s : Word) :
    D N (move i (i+1) (e s)) - move i (i+1) (D N (e s)) =
      (bit s i - bit s (i+1)) • e s := by
  simp only [D, LinearMap.sum_apply, map_sum, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem i hi (fun j _ hne => sub_eq_zero.mpr (off i j s hne.symm)), diag]

theorem weightDiff (N i : ℕ) : w N (i+1) - w N i = N + 1 - 2 * ((i:ℚ)+1) := by
  simp only [w, Nat.cast_add, Nat.cast_one]; ring

theorem telescope (N : ℕ) (s : Word) :
    (∑ i ∈ range N, w N (i+1) * (bit s i - bit s (i+1))) =
    ∑ i ∈ range N, (w N (i+1) - w N i) * bit s i :=
  have h : (∑ i ∈ range N, w N (i+1) * bit s (i+1)) = ∑ i ∈ range N, w N i * bit s i := by
    simpa only [show w N N = 0 by simp [w], show w N 0 = 0 by simp [w], zero_mul, add_zero] using
      (sum_range_succ' (fun i => w N i * bit s i) N).symm.trans
      (sum_range_succ (fun i => w N i * bit s i) N)
  by simp only [mul_sub, sub_mul, sum_sub_distrib, h]

def eig (N k d : ℕ) : ℚ := k * ((N:ℚ)+1) - 2*d

theorem weightSum (N : ℕ) (s : Word) (hs : s ⊆ range N) :
    (∑ i ∈ range N, w N (i+1) * (bit s i - bit s (i+1))) =
      eig N s.card (rank s) :=
  have h : (range N).filter (· ∈ s) = s := by
    ext i; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hs h, h⟩⟩
  by rw [telescope]
     simp only [weightDiff, bit, mul_ite, mul_one, mul_zero, ← sum_filter, h,
    sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum, eig, rank, Nat.cast_sum,
    Nat.cast_add, Nat.cast_one]

theorem bracket_e (N : ℕ) (s : Word) (hs : s ⊆ range N) :
    D N (U N (e s)) - U N (D N (e s)) = eig N s.card (rank s) • e s := by
  simp only [U, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, ← sum_sub_distrib,
    ← smul_sub, ← weightSum N s hs, sum_smul]
  exact sum_congr rfl fun i hi => by rw [commute N i hi, smul_smul]

def layer (N k d : ℕ) : Finset Word :=
  {s ∈ (range N).powerset | s.card = k ∧ rank s = d}

def G (N k d : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ (Set.range fun s : ↥(layer N k d) => e s.val)

theorem G_dim (N k d : ℕ) : finrank ℚ (G N k d) = (layer N k d).card :=
  (finrank_span_eq_card ((Finsupp.linearIndependent_single_one ℚ Word).comp
    (fun s : ↥(layer N k d) => s.val) Subtype.val_injective)).trans (Fintype.card_coe _)

instance (N k d : ℕ) : Module.Finite ℚ (G N k d) := Module.Finite.span_of_finite ℚ (Set.finite_range (fun s : ↥(layer N k d) => e s.val))


variable {N k d : ℕ} {v : V}

theorem G_induction {p : V → Prop} (hv : v ∈ G N k d)
    (basis : ∀ s : Word, s ⊆ range N → s.card = k → rank s = d → p (e s))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : ℚ) x, p x → p (a • x)) : p v :=
  Submodule.span_induction (p := fun v _ => p v)
    (fun _ h => h.elim fun s hx =>
      let hs := mem_filter.mp s.property
      hx ▸ basis s.val (mem_powerset.mp hs.1) hs.2.1 hs.2.2)
    zero (fun x y _ _ => add x y) (fun a x _ => smul a x) hv

theorem in_G {s : Word} (hs : s ⊆ range N) (hk : s.card = k) (hd : rank s = d) : e s ∈ G N k d :=
  Submodule.subset_span ⟨⟨s, mem_filter.mpr ⟨mem_powerset.mpr hs, hk, hd⟩⟩,rfl⟩

theorem bracket (hv : v ∈ G N k d) :
    D N (U N v) - U N (D N v) = eig N k d • v :=
  G_induction (p := fun x => D N (U N x) - U N (D N x) = eig N k d • x) hv
    (fun s h h₁ h₂ => by simpa only [h₁, h₂] using bracket_e N s h)
    (by simp)
    (fun x y hx hy => by simp only [map_add, add_sub_add_comm, hx, hy, smul_add])
    (fun a x hx => by simp only [map_smul, ← smul_sub, hx, smul_comm a])

theorem changing {s : Word} {i j : ℕ} (hi : i ∈ s) (hj : j ∉ s) :
    (change i j s).card = s.card ∧ rank (change i j s) + i = rank s + j :=
  have he : (∑ t ∈ s.erase i, (t+1)) + (i+1) = ∑ t ∈ s, (t+1) := sum_erase_add s (fun t => t+1) hi
  have h' : j ∉ s.erase i := fun h => hj (mem_erase.mp h).2
  by rw [change, card_insert_of_notMem h', card_erase_add_one hi, rank, sum_insert h', rank]; omega

theorem move_mem {s : Word} {i j t : ℕ} (h : s ⊆ range N)
    (hk : s.card = k) (hd : rank s = d) (hj : j < N) (ht : t+i = d+j) :
    move i j (e s) ∈ G N k t :=
  if h' : i ∈ s ∧ j ∉ s then
    let hm := changing h'.1 h'.2
    let hs : change i j s ⊆ range N :=
      insert_subset (mem_range.mpr hj) (Subset.trans (erase_subset _ _) h)
    by rw [move_e, if_pos h']; exact in_G hs (hm.1.trans hk) (by omega)
  else by rw [move_e, if_neg h']; exact (G N k t).zero_mem

theorem U_e (s : Word) (hs : s ⊆ range N) (hk : s.card=k) (hd : rank s=d) :
    U N (e s) ∈ G N k (d+1) := by
  simp only [U, LinearMap.sum_apply, LinearMap.smul_apply]
  exact (G N k (d+1)).sum_mem fun i hi =>
    have ilt := mem_range.mp hi
    if h : i+1=N then by simp only [show w N (i+1) = 0 by simp [h, w], zero_smul, Submodule.zero_mem]
    else (G N k (d+1)).smul_mem _ (move_mem hs hk hd (by omega) (by omega))

theorem D_e (s : Word) (hs : s ⊆ range N) (hk : s.card=k) (hd : rank s=d+1) :
    D N (e s) ∈ G N k d := by
  rw [D, LinearMap.sum_apply]
  exact (G N k d).sum_mem fun _ hi => move_mem hs hk hd (mem_range.mp hi) (by omega)

theorem U_mem (v : V) (hv : v ∈ G N k d) : U N v ∈ G N k (d+1) :=
  G_induction (p := fun x => U N x ∈ G N k (d+1)) hv U_e
    (by simp) (fun _ _ h h' => by simpa only [map_add] using (G N k (d+1)).add_mem h h')
    (fun a _ h => by simpa only [map_smul] using (G N k (d+1)).smul_mem a h)

theorem D_mem (hv : v ∈ G N k (d+1)) : D N v ∈ G N k d :=
  G_induction (p := fun x => D N x ∈ G N k d) hv D_e
    (by simp) (fun _ _ h h' => by simpa only [map_add] using (G N k d).add_mem h h')
    (fun a _ h => by simpa only [map_smul] using (G N k d).smul_mem a h)

theorem G_zero (hv : v ∈ G N k 0) (hk : 0<k) : v = 0 :=
  G_induction (p := fun x => x = 0) hv
    (fun s _ hc hd =>
      have h : 0 < rank s := sum_pos (fun i _ => Nat.succ_pos i) (card_pos.mp (by omega))
      False.elim (by omega))
    rfl (fun x y hx hy => by simp [hx, hy]) (fun a x hx => by simp [hx])

theorem eig_pos (h : 2*d < k*(N+1)) : 0 < eig N k d := by
  exact sub_pos.mpr (by exact_mod_cast h)

theorem lowering {a : ℚ} (hv : v ∈ G N k (d+1)) (ha : U N (D N v) = (-a) • v) :
    U N (D N (D N v)) = (-(a+eig N k d)) • D N v :=
  have e := bracket (D_mem hv)
  by rw [ha, map_smul] at e
     rw [neg_add, add_smul, neg_smul (eig N k d), ← sub_eq_add_neg]
     rw [← e, sub_sub_cancel]


/-- Lowering cannot produce a negative eigenvalue of U ∘ D below the middle. -/
theorem no_negative : ∀ d : ℕ, 2*d < k*(N+1) → ∀ x ∈ G N k d,
    ∀ a : ℚ, 0 < a → U N (D N x) = (-a) • x → x = 0
  | 0, h, x, hx, _, _, _ => G_zero hx (Nat.pos_of_mul_pos_right h)
  | d+1, h, x, hx, a, ha, he =>
    have hd : 2*d < k*(N+1) := by omega
    have hz := no_negative d hd (D N x) (D_mem hx) (a+eig N k d) (add_pos ha (eig_pos hd))
      (lowering hx he)
    have hz' : (-a) • x = 0 := by rw [← he, hz, map_zero]
    (smul_eq_zero.mp hz').resolve_left (neg_ne_zero.mpr ha.ne')

theorem U_kernel (hd : 2*d < k*(N+1)) (hv : v ∈ G N k d) (h : U N v = 0) : v = 0 :=
  no_negative d hd v hv (eig N k d) (eig_pos hd)
    (by rw [neg_smul, ← bracket hv, h, map_zero, zero_sub, neg_neg])

theorem layer_grows (hd : 2*d < k*(N+1)) :
    (layer N k d).card ≤ (layer N k (d+1)).card :=
  let f : G N k d →ₗ[ℚ] G N k (d+1) := (U N).restrict U_mem
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun x h => Subtype.ext (U_kernel hd x.property (congrArg Subtype.val h))))
  by rw [← G_dim, ← G_dim]
     exact LinearMap.finrank_le_finrank_of_injective hinj


theorem last_not_mem {s : Word} (hs : s ∈ (range N).powerset) : N ∉ s :=
  fun h => (lt_irrefl N) (mem_range.mp ((mem_powerset.mp hs) h))

theorem subsets (N : ℕ) (f : Word → ℕ[X]) :
    (∑ s ∈ (range (N+1)).powerset, f s) =
      (∑ s ∈ (range N).powerset, f s) + ∑ s ∈ (range N).powerset, f (insert N s) :=
  have inj : Set.InjOn (fun x : Word => insert N x) ((range N).powerset : Set Word) :=
    fun s hs t ht he => by
      simpa only [erase_insert (last_not_mem hs), erase_insert (last_not_mem ht)] using
        congrArg (fun x : Word => x.erase N) he
  have dis : Disjoint (range N).powerset ((range N).powerset.image (insert N)) :=
    disjoint_left.mpr fun _ hs ht =>
      last_not_mem hs ((mem_image.mp ht).elim fun a h => h.2 ▸ mem_insert_self N a)
  by rw [range_add_one, powerset_insert, sum_union dis, sum_image inj]

def weight (N k : ℕ) : ℕ[X] :=
  ∑ s ∈ (range N).powerset, if s.card=k then X^(rank s) else 0

theorem weight_zero (N : ℕ) : weight N 0 = 1 := by
  simp [weight, rank]

theorem weight_succ (N k : ℕ) :
    weight (N+1) (k+1) = weight N (k+1) + X^(N+1) * weight N k := by
  rw [weight, subsets, weight, weight, Finset.mul_sum]
  exact congrArg (_ + ·) <| sum_congr rfl fun s hs => by
    simp only [card_insert_of_notMem (last_not_mem hs), rank, sum_insert (last_not_mem hs),
      Nat.add_right_cancel_iff, pow_add, mul_ite, mul_zero]

theorem weight_eq : ∀ k N : ℕ, dist k N = weight N k
  | 0, N => by simp [dist, weight_zero]
  | k+1, 0 => by simp [dist, weight]
  | k+1, N+1 => by rw [dist, weight_eq (k+1) N, weight_eq k N, weight_succ]

theorem dist_coeff (k N d : ℕ) : (dist k N).coeff d = (layer N k d).card := by
  simp only [weight_eq, weight, layer, finset_sum_coeff, card_filter]
  exact sum_congr rfl fun s _ => by
    by_cases h : s.card=k <;> simp [h, coeff_X_pow, eq_comm]

theorem rect_coeff (m n j : ℕ) :
    (rect m n).coeff j = (layer (m+n) m (j+tri m)).card := by
  rw [← dist_coeff, staircase, coeff_X_pow_mul]

theorem grow (m n j : ℕ) (hj : 2*j < m*n) :
    (rect m n).coeff j ≤ (rect m n).coeff (j+1) := by
  rw [rect_coeff, rect_coeff, show j+1+tri m = j+tri m+1 by omega]
  exact layer_grows (by rw [Nat.mul_add, tri_twice,
    show m*(m+n+1) = m*n + m*(m+1) by ring]; omega)

theorem trans_rect (m n : ℕ) : rect m n = rect n m := by
  apply mul_right_cancel₀ (mul_ne_zero (fac_ne m) (fac_ne n))
  rw [rec_fac, mul_comm (fac m), rec_fac, Nat.add_comm]

theorem upper : ∀ m n i : ℕ, m*n < i → (rect m n).coeff i = 0
  | 0, n, i, hi => by simp [rect, coeff_one, show i≠0 by omega]
  | m+1, 0, i, hi => by simp [ coeff_one, show i≠0 by omega]
  | m+1, n+1, i, hi => by
    rw [rect.eq_3, coeff_add, coeff_X_pow_mul',
      upper (m+1) n i (by rw [Nat.mul_succ] at hi; omega),
      upper m (n+1) (i-(n+1)) (by rw [Nat.succ_mul] at hi; omega), ite_self, add_zero]
termination_by m n _ _ => m+n

def Reflect (m n : ℕ) : Prop := ∀ i j : ℕ, i+j=m*n → (rect m n).coeff i = (rect m n).coeff j

theorem shift_reflect {m n i j t : ℕ} (h : Reflect m n) (he : i+j=m*n+t) :
    (rect m n).coeff i = (X^t * rect m n).coeff j := by
  rw [coeff_X_pow_mul']
  split
  · exact h i _ (by omega)
  · exact upper m n i (by omega)

theorem rect_alt (m n : ℕ) :
    rect (m+1) (n+1) = rect m (n+1) + X^(m+1)*rect (m+1) n := by
  rw [trans_rect, rect.eq_3, trans_rect (n+1) m, trans_rect n (m+1)]

theorem reflectRect : ∀ m n : ℕ, Reflect m n
  | 0, n => fun i j h => by rw [show i=j by omega]
  | m+1, 0 => fun i j h => by rw [show i=j by omega]
  | m+1, n+1 => fun i j h =>
    calc
      _ = (rect (m+1) n).coeff i + (X^(n+1)*rect m (n+1)).coeff i := by
        rw [rect.eq_3, coeff_add]
      _ = (X^(m+1)*rect (m+1) n).coeff j + (rect m (n+1)).coeff j :=
        congrArg₂ (·+·)
          (shift_reflect (reflectRect (m+1) n) (h.trans (Nat.mul_succ _ _)))
          (shift_reflect (reflectRect m (n+1)) ((Nat.add_comm _ _).trans
            (h.trans (Nat.succ_mul _ _)))).symm
      _ = _ := by rw [rect_alt m n, coeff_add, Nat.add_comm]
termination_by m n => m+n

def inc (P : ℕ[X]) (i : ℕ) : ℕ :=
  match i with
  | 0 => P.coeff 0
  | i+1 => P.coeff (i+1) - P.coeff i

theorem inc_sum (m n : ℕ) : ∀ r : ℕ, 2*r ≤ m*n →
    ∑ i ∈ range (r+1), inc (rect m n) i = (rect m n).coeff r
  | 0, _ => by simp [inc]
  | r+1, h => by
    rw [sum_range_succ, inc_sum m n r (by omega), inc, Nat.add_sub_of_le (grow m n r (by omega))]

def blocks (c : ℕ) (P : ℕ[X]) : ℕ[X] :=
  ∑ i ∈ range (c/2+1), inc P i • (X^i * line (c-2*i))

theorem str_smul {c : ℕ} {P : ℕ[X]} (h : Strings c P) : ∀ a : ℕ, Strings c (a • P)
  | 0 => by simpa only [zero_smul] using Strings.zero c
  | a+1 => by simpa only [succ_nsmul] using Strings.add (str_smul h a) h

theorem str_init (c : ℕ) (P : ℕ[X]) : ∀ r : ℕ, r ≤ c/2+1 →
    Strings c (∑ i ∈ range r, inc P i • (X^i * line (c-2*i)))
  | 0, _ => by simpa using Strings.zero c
  | r+1, h =>
    let a := Strings.atom r (c-2*r)
    have b : Strings c (X^r * line (c-2*r)) := by rw [show 2*r+(c-2*r) = c by omega] at a; exact a
    by rw [sum_range_succ]; exact Strings.add (str_init c P _ (by omega)) (str_smul b _)


theorem block_at (c j i : ℕ) (hi : 2*i ≤ c) :
    (X^i * line (c-2*i)).coeff j = if i≤j ∧ i+j≤c then 1 else 0 := by
  rw [coeff_X_pow_mul', line_coeff]
  split_ifs <;> omega

theorem blocks_at (c j : ℕ) (P : ℕ[X]) :
    (blocks c P).coeff j = ∑ i ∈ range (c/2+1), if i≤j ∧ i+j≤c then inc P i else 0 :=
  by rw [blocks, finset_sum_coeff]
     exact sum_congr rfl fun i hi =>
       have hh := mem_range.mp hi
       by rw [coeff_smul, block_at c j i (by omega), nsmul_eq_mul, Nat.cast_id,
          mul_ite, mul_zero, mul_one]

theorem blocks_eval (c j : ℕ) (P : ℕ[X]) (hj : j ≤ c) :
    (blocks c P).coeff j = ∑ i ∈ range (min j (c-j)+1), inc P i := by
  rw [blocks_at, ← sum_filter]
  exact sum_congr (Finset.ext fun i => by simp only [mem_filter, mem_range]; omega)
    (fun _ _ => rfl)

theorem blocks_rect (m n : ℕ) : blocks (m*n) (rect m n) = rect m n :=
  Polynomial.ext fun j =>
    if hj : j ≤ m*n then by
      rw [blocks_eval _ _ _ hj, inc_sum m n _ (by omega)]
      exact if h : j ≤ m*n-j then by rw [min_eq_left h]
        else by rw [min_eq_right (by omega)]; exact reflectRect m n _ _ (by omega)
    else by
      rw [blocks_at, upper m n j (by omega)]
      exact sum_eq_zero (fun i _ => if_neg (by omega))

end
end DK72.Sl

namespace DK72

/-- Sylvester's theorem for all Gaussian binomial polynomials. -/
theorem sylvester : Sylvester :=
  fun m n => (Sl.blocks_rect m n) ▸
    (show Strings (m*n) (Sl.blocks (m*n) (rect m n)) from Sl.str_init _ _ _ le_rfl)

theorem wings_all (m n : ℕ) (hmn : m ≤ n) : Wings m n := wings m n hmn sylvester

theorem unimodal_of_curvature (m n : ℕ) (hmn : m ≤ n) (hc : Central m n) :
    Unimodal (F m n) :=
  unimodal_of_central (wings_all m n hmn) hc

end DK72



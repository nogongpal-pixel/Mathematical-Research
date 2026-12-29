import Normalizer

/-! A finite exponential-moment bound for the total number of hits
on a small subset of letters in a family of distinct words. -/
namespace QueensMass
open QueensPadding QueensChain QueensAMGM QueensExposure QueensPerm

variable {α : Type}

/-- Crude Stirling lower bound, sufficient for small sets. -/
theorem fact_lower (n : Nat) : n^n ≤ 4^n * fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih =>
    have twice (d : Nat) (hd : 2*d ≤ n+1) : (n+1)^d ≤ 2*n^d := by
      apply Nat.le_of_mul_le_mul_left (c := n+1) _ (Nat.succ_pos _)
      calc
        _ ≤ (2*(n+1-d)) * (n+1)^d := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((n+1-d) * (n+1)^d) := Nat.mul_assoc _ _ _
        _ ≤ 2 * ((n+1) * n^d) := Nat.mul_le_mul_left _ (bernoulli d n)
        _ = _ := by ac_rfl
    have step : (n+1)^n ≤ 4*n^n := by
      have h := Nat.mul_le_mul (twice (n/2) (by omega)) (twice ((n+1)/2) (by omega))
      rw [← Nat.pow_add, Nat.mul_mul_mul_comm, ← Nat.pow_add,
        show n/2+(n+1)/2=n by omega] at h
      exact h
    rw [Nat.pow_succ, Nat.pow_succ, fact]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans step (Nat.mul_le_mul_left 4 ih)))
      (Nat.le_of_eq (by ac_rfl))

theorem total_subset [DecidableEq α] {A B : List α} (nd : A.Nodup)
    (sub : ∀ x ∈ A, x ∈ B) (f : α → Nat) : total A f ≤ total B f := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := sub x List.mem_cons_self
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have p : total B f = total (x::B.erase x) f :=
      sum_perm ((List.perm_cons_erase hx).map f)
    rw [p, total_cons, total_cons]
    refine Nat.add_le_add_left (ih nd' ?_) _
    intro y hy
    have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
    exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem x hy))

def words (S : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => S.flatMap fun x => (words S n).map (List.cons x)

theorem in_words {S X : List α} {n : Nat} (len : X.length = n)
    (sup : ∀ x ∈ X, x ∈ S) : X ∈ words S n := by
  subst n
  induction X with
  | nil => exact List.mem_cons_self
  | cons x xs ih =>
    exact List.mem_flatMap.mpr ⟨x,sup _ List.mem_cons_self,List.mem_map.mpr
      ⟨xs,ih (fun y hy => sup y (List.mem_cons_of_mem x hy)),rfl⟩⟩

theorem words_sum (S : List α) (n : Nat) (w : α → Nat) :
    total (words S n) (fun X => mult X w) = (total S w)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, total_flatMap, Nat.pow_succ, Nat.mul_comm, ← ih, ← total_mul]
    refine congrArg List.sum (List.map_congr_left ?_)
    intro e _
    calc
      _ = total (words S n) (fun X => mult X w * w e) := by
        unfold total
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left ?_)
        intro X _
        exact Nat.mul_comm _ _
      _ = total (words S n) (fun X => mult X w) * w e := total_mul _ _ _
      _ = _ := Nat.mul_comm _ _

theorem mult_power (S : List α) (k : Nat) (w : α → Nat) :
    mult S (fun e => k ^ w e) = k ^ total S w := by
  induction S with
  | nil => rfl
  | cons e S ih => rw [mult_cons, total_cons, Nat.pow_add, ih]

variable [DecidableEq α]

def hits (X : List α) (e : α) := total X (fun x => indicator x e)
def frequency (paths : List (List α)) (e : α) := total paths (fun X => hits X e)

theorem indicator_symm (x y : α) : indicator x y = indicator y x := by
  simp [indicator, eq_comm]

theorem total_hits (X T : List α) : total X (hits T) = total T (hits X) := by
  unfold hits
  rw [interchange]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x _
  refine congrArg List.sum (List.map_congr_left ?_)
  intro y _
  exact indicator_symm _ _

theorem no_hit {X : List α} {e : α} (h : e ∉ X) : hits X e = 0 := by
  have le : hits X e ≤ total X (fun _ => 0) := by
    apply total_le
    intro x hx
    simp [indicator, show x ≠ e from fun he => h (he ▸ hx)]
  rw [total_const, Nat.mul_zero] at le
  exact Nat.eq_zero_of_le_zero le

theorem hits_le {X : List α} (nd : X.Nodup) (e : α) : hits X e = 0 ∨ hits X e = 1 := by
  by_cases he : e ∈ X
  · exact .inr (unique_hit nd he)
  · exact .inl (no_hit he)

theorem hits_eq {X : List α} (nd : X.Nodup) {e : α} (he : e ∈ X) :
    hits X e = 1 := unique_hit nd he

theorem total_hits_subset {S T : List α} (nd : S.Nodup) (sup : ∀ e ∈ T, e ∈ S) :
    total S (hits T) = T.length := by
  rw [total_hits]
  have h : total T (hits S) = total T (fun _ => 1) :=
    congrArg List.sum (List.map_congr_left fun e he => hits_eq nd (sup e he))
  rw [h,total_const,Nat.mul_one]

theorem total_freq {S : List α} {paths : List (List α)} {K : Nat}
    (nd : S.Nodup) (sup : ∀ X ∈ paths, ∀ e ∈ X, e ∈ S)
    (len : ∀ X ∈ paths, X.length = K) : total S (frequency paths) = paths.length * K := by
  unfold frequency
  rw [interchange, ← total_const]
  exact congrArg List.sum (List.map_congr_left fun X hX =>
    (total_hits_subset nd (sup X hX)).trans (len X hX))

theorem exp_sum_bound {S T : List α} {paths : List (List α)} {n : Nat}
    (sn : S.Nodup) (tn : T.Nodup) (sub : ∀ x ∈ T, x ∈ S)
    (nd : paths.Nodup) (len : ∀ X ∈ paths, X.length = n)
    (sup : ∀ X ∈ paths, ∀ e ∈ X, e ∈ S) (k : Nat) :
    k ^ total T (frequency paths) * paths.length ^ paths.length ≤
      ((S.length + T.length*k)^n)^paths.length := by
  let w := fun e => k ^ hits T e
  have weight : total S w ≤ S.length + T.length*k := by
    have b : total S w ≤ total S (fun e => 1 + hits T e * k) := by
      apply total_le
      intro x _
      unfold w
      rcases hits_le tn x with h|h <;> simp [h]
    rw [total_add, total_const, Nat.mul_one, total_mul, total_hits_subset sn sub] at b
    exact b
  have upper : total paths (fun X => mult X w) ≤ (S.length + T.length*k)^n := by
    have sub' := fun X hX => in_words (len X hX) (sup X hX)
    refine Nat.le_trans (total_subset nd sub' _) ?_
    rw [words_sum]
    exact Nat.pow_le_pow_left weight n
  have ident : mult paths (fun X => mult X w) = k^total T (frequency paths) := by
    unfold frequency
    rw [interchange, ← mult_power]
    refine mult_congr ?_
    intro X _
    rw [← total_hits, ← mult_power]
  have est := amgm (paths.map (fun X => mult X w))
  rw [List.length_map] at est
  rw [← ident]
  exact Nat.le_trans est (Nat.pow_le_pow_left upper _)

#print axioms exp_sum_bound
end QueensMass

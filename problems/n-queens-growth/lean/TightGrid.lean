import GridEntropy

/-!
# Uniform grid entropy bound with the constant four

Each diagonal slack vector can be normalized to exactly 2n coordinates
of total weight nD. At cutoff n−1 add one completely unused line. At
cutoff n remove one of the two completely unused outer lines. In either
case this preserves the normalized entropy ratio, giving a factor of
two per normalized unit of slack in each family.
-/
namespace QueensGrid
open QueensGeometry QueensAMGM QueensChain QueensPadding
open QueensGrowth (moment)

variable {n D t : Nat} {X : Matrix}

private theorem positive_support (w : List Nat) :
    ∃ u : List Nat, u.length ≤ w.length ∧ u.sum = w.sum ∧ moment u = moment w ∧
      ∀ x ∈ u, 0 < x := by
  induction w with
  | nil => exact ⟨[],Nat.le_refl _,rfl,rfl,by simp⟩
  | cons x w ih =>
    obtain ⟨u,le,h,eq,pos⟩ := ih
    cases x with
    | zero => exact ⟨u,Nat.le_trans le (Nat.le_succ _),by simpa using h,
        by simpa [moment] using eq,pos⟩
    | succ x =>
      exact ⟨(x+1)::u,Nat.succ_le_succ le,by simp [h],
        congrArg ((x+1)^(x+1) * ·) eq,List.forall_mem_cons.mpr ⟨Nat.succ_pos _,pos⟩⟩

private theorem support (hn : 0 < n) (w : List Nat) {a : Nat} (sum : w.sum = n*D)
    (len : w.length ≤ n*a) : D^(n*D) ≤ moment w * a^(n*D) := by
  obtain ⟨u,le,h,eq,pos⟩ := positive_support w
  have bound := QueensGrowth.entropy_bound u pos
  rw [h,sum,eq] at bound
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n*D) hn)
  rw [← Nat.mul_pow n]
  refine Nat.le_trans bound (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_trans le len) _)) ?_)
  rw [Nat.mul_pow n]
  exact Nat.le_of_eq (by ac_rfl)

private theorem outer_slack (ok : Admissible n D X) {f : Cell → Int}
    (hf : f=plusLine ∨ f=diag) : D ∈ slackList n D X f := by
  have zero : load X f (2*(n:Int)) = 0 := by
    unfold load
    refine Eq.trans (total_congr (g := fun _ => 0) ?_) (by rw [total_const,Nat.mul_zero])
    intro p hp
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := ok.inside p hp
    apply if_neg
    rcases hf with rfl|rfl
    · unfold plusLine; omega
    · unfold diag; omega
  exact List.mem_map.mpr ⟨(n:Int),signed_mem.mpr (by omega),by rw [zero,Nat.sub_zero]⟩

private theorem tight_line (hn : 0 < n) (hD : 0 < D) (ok : Admissible n D X)
    (lo : n-1 ≤ t) (hi : t ≤ n) {f : Cell → Int} (hf : f=plusLine ∨ f=diag) :
    D^((2*t+1-n)*D) ≤ lineMoment t D X f * 2^(n*D) := by
  let w := slackList t D X f
  have h : w.sum = (2*t+1-n)*D := line_mass ok lo hf
  have len : w.length = 2*t+1 := by unfold w slackList; rw [List.length_map,signed_length]
  change _ ≤ moment w * _
  by_cases same : t=n
  · have mem : D ∈ w := by unfold w; rw [same]; exact outer_slack ok hf
    have perm := List.perm_cons_erase mem
    have e := sum_perm perm
    have l := perm.length_eq
    rw [List.sum_cons] at e
    rw [List.length_cons] at l
    have m : moment w = D^D * moment (w.erase D) := prod_perm (perm.map (fun a => a^a))
    have split : (2*t+1-n)*D = D+n*D := by rw [show 2*t+1-n=n+1 by omega,Nat.succ_mul]; omega
    have est := support (D := D) (a := 2) hn (w.erase D) (by omega) (by omega)
    rw [split,Nat.pow_add,m,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ est
  have split : D+(2*t+1-n)*D = n*D := by
    rw [Nat.add_comm,← Nat.succ_mul,show (2*t+1-n).succ=n by omega]
  have est := support (D := D) (a := 2) hn (D::w)
    (by rw [List.sum_cons,h,split]) (by rw [List.length_cons]; omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := D) hD)
  rw [← Nat.pow_add,split,← Nat.mul_assoc]
  exact est

theorem tight_entropy (hn : 0 < n) (hD : 0 < D) (ok : Admissible n D X)
    (lo : n-1 ≤ t) (hi : t ≤ n) :
    massPower n t D ≤ gridMoment t D X * ((4*n)^n)^D := by
  have cells : D^(n*D) ≤ cellMoment X * n^(n*D) :=
    support hn _ (cell_mass ok) (by rw [List.length_map]; exact matrix_size ok)
  have both := Nat.mul_le_mul (tight_line hn hD ok lo hi (.inl rfl))
    (tight_line hn hD ok lo hi (.inr rfl))
  unfold massPower gridMoment slackMoment
  rw [show 4*t+2-n = n+((2*t+1-n)+(2*t+1-n)) by omega,Nat.add_mul,Nat.add_mul,
      Nat.pow_add,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul cells both)
  rw [← Nat.pow_mul (4*n),Nat.mul_pow 4,show 4 = 2*2 by rfl,Nat.mul_pow 2]
  exact Nat.le_of_eq (by ac_rfl)

#print axioms tight_entropy
end QueensGrid

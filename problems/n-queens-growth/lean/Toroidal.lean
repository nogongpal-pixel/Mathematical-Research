import ToroidalBase

/-!
# Extracting a common diagonal profile

At each residue there are two possible representatives in [0,2n). Two bits
record the choices on the two diagonal families. A largest colour class is
therefore a compatible family of at least T(n) / 4^n toroidal permutations.
No divisibility condition on n is required for the finite inequality.
-/
namespace QueensBlocks
variable {α β : Type} {n : Nat}

private abbrev Bits := Bool × Bool

private def alphabet : List Bits :=
  [(false,false),(false,true),(true,false),(true,true)]

private theorem alphabet_all (b : Bits) : b ∈ alphabet := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> decide

private def upper (v : Fin n → Int) (r : Fin n) : Bool :=
  (List.finRange n).any (fun x => decide (v x % (n:Int) = (r.val:Int) ∧ (n:Int) ≤ v x))

private theorem upper_iff {v : Fin n → Int} (hv : ResidueInj v) {x r : Fin n}
    (hr : v x % (n:Int) = (r.val:Int)) : upper v r = true ↔ (n:Int) ≤ v x := by
  rw [upper,List.any_eq_true]
  constructor
  · rintro ⟨y,_,he⟩
    obtain ⟨hr',hi⟩ := of_decide_eq_true he
    have eq := hv y x (hr'.trans hr.symm)
    exact eq ▸ hi
  · exact fun h => ⟨x,all_fin x,decide_eq_true ⟨hr,h⟩⟩

private theorem lift_equal {v w : Fin n → Int} (hv : ResidueInj v) (hw : ResidueInj w)
    (bits : ∀ i, upper v i = upper w i) {x y : Fin n}
    (bx : 0 ≤ v x ∧ v x < 2*(n:Int)) (by' : 0 ≤ w y ∧ w y < 2*(n:Int))
    (e : v x % (n:Int) = w y % (n:Int)) : v x = w y := by
  have hn : (n:Int) ≠ 0 := by have := x.isLt; omega
  have hlo := Int.emod_nonneg (v x) hn
  have hhi := Int.emod_lt (v x) hn
  let r : Fin n := ⟨(v x % (n:Int)).toNat,by omega⟩
  have hr : v x % (n:Int) = (r.val:Int) := by dsimp [r]; omega
  have eq : (n:Int) ≤ v x ↔ (n:Int) ≤ w y := by
    rw [← upper_iff hv hr, bits r, upper_iff hw (e.symm.trans hr)]
  by_cases h : (n:Int) ≤ v x
  · have red : ∀ z : Int, (n:Int) ≤ z → z < 2*(n:Int) → z % (n:Int) = z - n := by
      intro z h₁ h₂
      calc
        z % (n:Int) = ((z-n)+n) % (n:Int) := by rw [Int.sub_add_cancel]
        _ = z-n := by rw [Int.add_emod_self, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [red _ h bx.2, red _ (eq.mp h) by'.2] at e
    omega
  · rw [Int.emod_eq_of_lt bx.1 (by omega), Int.emod_eq_of_lt by'.1 (by omega)] at e
    exact e

private def colour (f : Micro n) : Fin n → Bits :=
  fun r => (upper (plus f) r, upper (minus f) r)

private theorem class_profile (H : List (Micro n)) (nd : H.Nodup)
    (sub : ∀ f ∈ H, Toroidal f)
    (hc : ∀ f ∈ H, ∀ g ∈ H, colour f = colour g) : Profile n H := by
  refine ⟨nd,fun f hf => (sub f hf).1,?_,?_,?_,?_⟩
  · intro f hf x y e
    apply (sub f hf).2.1
    exact congrArg (fun z : Int => z % (n:Int)) (show plus f x = plus f y by unfold plus; omega)
  · intro f hf x y e
    apply (sub f hf).2.2
    exact congrArg (fun z : Int => z % (n:Int)) (show minus f x = minus f y by unfold minus; omega)
  · intro f hf g hg x y m hm
    have e : plus f x = plus g y + m*(n:Int) := hm
    exact lift_equal (sub f hf).2.1 (sub g hg).2.1
      (fun i => congrArg Prod.fst (congrFun (hc f hf g hg) i)) (x := x) (y := y)
      (by unfold plus; omega) (by unfold plus; omega) (by rw [e,Int.add_mul_emod_self])
  · intro f hf g hg x y m hm
    have e : minus f x = minus g y + m*(n:Int) := by unfold minus; omega
    have same := lift_equal (sub f hf).2.2 (sub g hg).2.2
      (fun i => congrArg Prod.snd (congrFun (hc f hf g hg) i)) (x := x) (y := y)
      (by unfold minus; omega) (by unfold minus; omega) (by rw [e,Int.add_mul_emod_self])
    unfold minus at same
    omega

private theorem max_score (xs : List α) (a : α) (score : α → Nat) :
    ∃ y : α, ∀ b ∈ xs, score b ≤ score y := by
  induction xs with
  | nil => exact ⟨a, by simp⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := ih
    by_cases h : score x ≤ score y
    · exact ⟨y, List.forall_mem_cons.mpr ⟨h,hy⟩⟩
    · exact ⟨x, List.forall_mem_cons.mpr ⟨Nat.le_refl _,
        fun b hb => Nat.le_trans (hy b hb) (by omega)⟩⟩

private theorem upper_flat {f : β → List α} {xs : List β} {s : Nat}
    (h : ∀ b ∈ xs, (f b).length ≤ s) : (xs.flatMap f).length ≤ xs.length * s := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    have := ih ht
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

/-- A profile shared by at least a 4⁻ⁿ fraction of the toroidal solutions. -/
theorem profile_exists (n : Nat) :
    ∃ H : List (Micro n), Profile n H ∧ (toroidal n).length ≤ 4^n * H.length := by
  letI : DecidableEq (Micro n) := functionDecEq n
  letI : DecidableEq (Fin n → Bits) := functionDecEq n
  let family := fun b : Fin n → Bits => (toroidal n).filter (fun f => decide (colour f = b))
  let bins := words alphabet n
  obtain ⟨b,hb⟩ := max_score bins (fun _ => (false,false)) (fun a => (family a).length)
  refine ⟨family b,?_,?_⟩
  · apply class_profile _ ((toroidal_nd n).filter _)
    · exact fun f hf => mem_toroidal.mp (List.mem_filter.mp hf).1
    · intro f hf g hg
      have ef : colour f = b := of_decide_eq_true (List.mem_filter.mp hf).2
      have eg : colour g = b := of_decide_eq_true (List.mem_filter.mp hg).2
      exact ef.trans eg.symm
  · have len : bins.length = 4^n := words_length alphabet n
    rw [← len]
    apply Nat.le_trans _ (upper_flat (f := family) hb)
    apply QueensOrient.size_bound (toroidal_nd n)
    intro f hf
    exact List.mem_flatMap.mpr ⟨colour f,words_mem alphabet_all _,
      List.mem_filter.mpr ⟨hf,decide_eq_true rfl⟩⟩

end QueensBlocks

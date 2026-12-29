import BlockDefs
import BlockCap

/-! Five blocks of a common microprofile. The outer permutation
    1,3,0,2,4 has distinct sums and distinct differences. -/

namespace QueensBlocks
open QueensGeometry QueensOrient

variable {b n : Nat} {c : Int}

def outer (a : Fin 5) : Int :=
  match a.val with
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | 3 => 2
  | _ => 4

theorem outer_bounds : ∀ a : Fin 5, 0 ≤ outer a ∧ outer a ≤ 4 ∧
    -2 ≤ outer a - a.val ∧ outer a - a.val ≤ 2 ∧ 1 ≤ outer a + a.val := by decide

theorem outer_inj : ∀ a z : Fin 5, outer a = outer z → a = z := by decide
theorem outer_sum : ∀ a z : Fin 5, outer a + a.val = outer z + z.val → a = z := by decide
theorem outer_diff : ∀ a z : Fin 5, outer a - a.val = outer z - z.val → a = z := by decide

def blockEdge (b : Nat) (a : Fin 5) (f : Micro n) (x : Fin n) : Cell :=
  (2*(b:Int) + 1 + (a.val:Int)*(n:Int) + x.val,
    2*(b:Int) + 5*(n:Int) + 1 + outer a * (n:Int) + (f x).val)

theorem slice_lt {u v : Int} (x y : Fin n) (lt : u < v) :
    u * (n:Int) + x.val < v * (n:Int) + y.val := by
  have h := Int.mul_le_mul_of_nonneg_right (show u + 1 ≤ v by omega)
    (show 0 ≤ (n:Int) by omega)
  rw [Int.add_mul, Int.one_mul] at h
  omega

theorem slice_eq {u v : Int} (x y : Fin n)
    (h : u * (n:Int) + x.val = v * (n:Int) + y.val) : u = v ∧ x = y := by
  have uv : u = v := by
    rcases Int.lt_trichotomy u v with l|r|g
    · exact False.elim (Int.ne_of_lt (slice_lt x y l) h)
    · exact r
    exact False.elim (Int.ne_of_lt (slice_lt y x g) h.symm)
  subst v
  exact ⟨rfl, Fin.ext (by omega)⟩

structure Window (b n : Nat) (p : Cell) : Prop where
  lo : 2*(b:Int) < p.1
  lo' : p.1 ≤ 2*(b:Int) + 5*(n:Int)
  hi : 2*(b:Int) + 5*(n:Int) < p.2
  hi' : p.2 ≤ 2*(b:Int) + 10*(n:Int)
  gap : 2*(n:Int) < p.2 - p.1
  gap' : p.2 - p.1 < 8*(n:Int)
  sum : 4*(b:Int) + 6*(n:Int) + 2 ≤ p.1 + p.2

theorem edge_window (b : Nat) (a : Fin 5) (f : Micro n) (x : Fin n) :
    Window b n (blockEdge b a f x) := by
  obtain ⟨oa,ob,da,db,sa⟩ := outer_bounds a
  have mul {u v : Int} (h : u ≤ v) := Int.mul_le_mul_of_nonneg_right h
    (show 0 ≤ (n:Int) by omega)
  have a1 := mul (show 0 ≤ (a.val:Int) by omega)
  have a2 := mul (show (a.val:Int) ≤ 4 by omega)
  have o1 := mul oa
  have o2 := mul ob
  have d1 := mul da
  have d2 := mul db
  have s1 := mul sa
  simp only [Int.sub_mul, Int.add_mul, Int.zero_mul, Int.one_mul] at a1 o1 d1 d2 s1
  constructor <;> simp only [blockEdge] <;> omega

theorem Window.valid {p : Cell} (w : Window b n p) : Valid (b+5*n) p ∧ p.1 < p.2 := by
  obtain ⟨_,_,_,_,_,_,_⟩ := w
  unfold Valid
  omega

theorem Window.cap {p : Cell} (hhi : 5*b ≤ 3*n) (w : Window b n p) :
    p.1 + p.2 ≤ (Queens.cap (b+5*n) : Int) := by
  obtain ⟨_,_,_,_,_,_,_⟩ := w
  unfold Queens.cap
  omega

theorem before_window {p q : Cell} (hhi : 5*b ≤ 3*n) (hc : c = 0 ∨ c = 1)
    (v : Valid b p) (s : p.1 + p.2 ≤ (Queens.cap b : Int)) (w : Window b n q) :
    Before c p q := by
  obtain ⟨_,_,_,_,_,_,_⟩ := w
  unfold Valid at v
  unfold Queens.cap at s
  refine ⟨?_, ?_, ?_⟩
  · unfold key
    omega
  · intro i h1 h2
    unfold Primary at h1 h2
    omega
  · intro d h1 h2
    unfold Label at h1 h2
    omega

theorem window_before {p q : Cell} (hlo : n ≤ 2*b) (hc : c = 0 ∨ c = 1)
    (w : Window b n p) (z : Window b n q)
    (lo : p.1 < q.1) (hi : p.2 ≠ q.2)
    (diff : p.2 - p.1 ≠ q.2 - q.1) (sum : p.2 + p.1 ≠ q.2 + q.1) : Before c p q := by
  obtain ⟨_,_,_,_,_,_,_⟩ := w
  obtain ⟨_,_,_,_,_,_,_⟩ := z
  refine ⟨?_, ?_, ?_⟩
  · unfold key
    omega
  · intro i h1 h2
    unfold Primary at h1 h2
    omega
  · intro d h1 h2
    unfold Label at h1 h2
    omega

end QueensBlocks

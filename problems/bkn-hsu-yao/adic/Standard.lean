/-
Model ID: GPT-6 (exact ID unavailable)
Standard monomials for the coordinate algebra of G_m times two SL2s.
A standard term never uses the two off-diagonal entries together.
-/
import Symmetric

noncomputable section
namespace BKN.Five.Standard
open Filter Topology
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

/-- Four exponents in row-major order, with no reduction imposed yet. -/
@[ext] structure Quad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Quad.reduced (e : Quad) : Prop := e.b = 0 ∨ e.c = 0

def Quad.len (e : Quad) := e.a + e.b + e.c + e.d

/-- Two determinant equations over an arbitrary coefficient ring. -/
structure Point (R : Type*) [CommRing R] where
  z : Rˣ
  x : Idx → R
  y : Idx → R
  dx : x (0,0) * x (1,1) - x (0,1) * x (1,0) = 1
  dy : y (0,0) * y (1,1) - y (0,1) * y (1,0) = 1

variable {R : Type*} [CommRing R]

def Quad.eval (e : Quad) (x : Idx → R) :=
  x (0,0)^e.a * x (0,1)^e.b * x (1,0)^e.c * x (1,1)^e.d

abbrev StdTerm := {s : ℤ × Quad × Quad // s.2.1.reduced ∧ s.2.2.reduced}

def raw (p : Point R) (k : ℤ) (e f : Quad) : R :=
  ↑(p.z ^ k) * e.eval p.x * f.eval p.y

def atom (p : Point R) (i : StdTerm) := raw p i.val.1 i.val.2.1 i.val.2.2

variable [Algebra F R]

def space (p : Point R) : Submodule F R :=
  Submodule.span F (Set.range (atom p))

/-- Straighten a determinant factor in a single matrix, keeping
the other factors fixed throughout the reduction. -/
lemma Quad.straighten (x : Idx → R)
    (dx : x (0,0) * x (1,1) - x (0,1) * x (1,0) = 1)
    (C : R) (V : Submodule F R)
    (h : ∀ e : Quad, e.reduced → C * e.eval x ∈ V) :
    ∀ e : Quad, C * e.eval x ∈ V
  | ⟨a, 0, c, d⟩ => h _ (.inl rfl)
  | ⟨a, b+1, 0, d⟩ => h _ (.inr rfl)
  | ⟨a, b+1, c+1, d⟩ => by
    refine (show C * (Quad.mk a (b+1) (c+1) d).eval x =
      C * (Quad.mk (a+1) b c (d+1)).eval x - C * (Quad.mk a b c d).eval x
      from ?_).symm ▸ V.sub_mem (straighten x dx C V h ⟨a+1,b,c,d+1⟩)
        (straighten x dx C V h ⟨a,b,c,d⟩)
    simp only [eval,pow_succ]
    linear_combination -C * x (0,0)^a * x (0,1)^b * x (1,0)^c * x (1,1)^d * dx
termination_by e => e.b

lemma raw_mem (p : Point R) (k : ℤ) (e f : Quad) :
    raw p k e f ∈ space p := by
  refine Quad.straighten p.y p.dy _ (space p) (fun u hu => ?_) f
  rw [mul_right_comm]
  refine Quad.straighten p.x p.dx _ (space p) (fun v hv => ?_) e
  rw [mul_right_comm]
  exact Submodule.subset_span (Set.mem_range_self (f := atom p) (⟨(k,v,u),hv,hu⟩ : StdTerm))

def Quad.join (s t : Quad) : Quad :=
  ⟨s.a+t.a,s.b+t.b,s.c+t.c,s.d+t.d⟩

omit [Algebra F R] in
lemma raw_mul (p : Point R) (k l : ℤ) (e f e' f' : Quad) :
    raw p k e f * raw p l e' f' = raw p (k+l) (e.join e') (f.join f') := by
  simp only [raw,Quad.eval,Quad.join,pow_add,zpow_add,Units.val_mul]
  ac_rfl

lemma space_mul (p : Point R) : space p * space p ≤ space p := by
  rw [space, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  change atom p i * atom p j ∈ space p
  rw [atom,atom,raw_mul]
  exact raw_mem p _ _ _

lemma scalar (e : ℤ) (p : Point R) : (↑(p.z ^ e) : R) ∈ space p := by
  simpa only [raw,Quad.eval,pow_zero,one_mul,mul_one] using
    raw_mem p e ⟨0,0,0,0⟩ ⟨0,0,0,0⟩

def coordinate : Idx → Quad
  | (0,0) => ⟨1,0,0,0⟩
  | (0,1) => ⟨0,1,0,0⟩
  | (1,0) => ⟨0,0,1,0⟩
  | (1,1) => ⟨0,0,0,1⟩

omit [Algebra F R] in
lemma eval_coordinate (x : Idx → R) (i : Idx) : (coordinate i).eval x = x i := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [coordinate,Quad.eval]

lemma x_mem (p : Point R) (i : Idx) : p.x i ∈ space p := by
  simpa only [raw,eval_coordinate,show (Quad.mk 0 0 0 0).eval p.y = 1 from
    by simp [Quad.eval],zpow_zero,Units.val_one,mul_one,one_mul] using
    raw_mem p 0 (coordinate i) ⟨0,0,0,0⟩

lemma y_mem (p : Point R) (i : Idx) : p.y i ∈ space p := by
  simpa only [raw,eval_coordinate,show (Quad.mk 0 0 0 0).eval p.x = 1 from
    by simp [Quad.eval],zpow_zero,Units.val_one,mul_one,one_mul] using
    raw_mem p 0 ⟨0,0,0,0⟩ (coordinate i)

def family (p : Point R) : Subalgebra F R where
  carrier := space p
  add_mem' := (space p).add_mem
  mul_mem' := fun hx hy => Submodule.mul_le.mp (space_mul p) _ hx _ hy
  algebraMap_mem' c := by
    simpa only [zpow_zero,Units.val_one,Algebra.smul_def,mul_one] using
      (space p).smul_mem c (scalar 0 p)

/-- A variable point over a small commutative F-algebra. -/
structure Sample where
  R : Type
  [comm : CommRing R]
  [alg : Algebra F R]
  p : Point R

attribute [local instance] Sample.comm Sample.alg

abbrev All := (s : Sample) → s.R

def universal : Point All where
  z := Units.mkOfMulEqOne (fun s => ↑s.p.z) (fun s => ↑s.p.z⁻¹)
      (funext fun s => Units.mul_inv s.p.z)
  x i := fun s => s.p.x i
  y i := fun s => s.p.y i
  dx := funext fun s => s.p.dx
  dy := funext fun s => s.p.dy

def algebra := family universal

def eval (s : Sample) : All →ₐ[F] s.R := Pi.evalAlgHom F _ s

def ofG (g : G) : Point F where
  z := g.1
  x i := g.2.1 i.1 i.2
  y i := g.2.2 i.1 i.2
  dx := (Matrix.det_fin_two _).symm.trans g.2.1.det_coe
  dy := (Matrix.det_fin_two _).symm.trans g.2.2.det_coe

def sample (g : G) : Sample where
  R := F
  p := ofG g

def restrict : All →ₐ[F] (G → F) where
  toFun u g := u (sample g)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma eval_atom (s : Sample) (i : StdTerm) :
    eval s (atom universal i) = atom s.p i := by
  have he : Units.map (eval s).toMonoidHom universal.z = s.p.z := Units.ext rfl
  have hz (k : ℤ) : eval s (↑(universal.z ^ k)) = (↑(s.p.z ^ k) : s.R) :=
    congrArg (fun u : s.Rˣ => (u : s.R))
      ((map_zpow (Units.map (eval s).toMonoidHom) universal.z k).trans
       (congrArg (fun u : s.Rˣ => u ^ k) he))
  simp only [atom,raw,Quad.eval,map_mul,map_pow,hz]
  rfl

def value (i : StdTerm) (g : G) := atom (ofG g) i

lemma restrict_atom (i : StdTerm) : restrict (atom universal i) = value i :=
  funext fun g => eval_atom (sample g) i

/-- Realization on all affine group coordinates, independent of a big cell. -/
lemma lift {v : G → F} (hv : Generated GroupCoordinate v) :
    ∃ a ∈ algebra, restrict a = v := by
  induction hv with
  | coord h =>
    cases h with
    | z => exact ⟨↑universal.z, by simpa only [zpow_one] using scalar 1 universal,rfl⟩
    | zi => exact ⟨↑universal.z⁻¹, by simpa only [zpow_neg_one] using scalar (-1) universal,
        funext fun g => Units.val_inv_eq_inv_val g.1⟩
    | a i => exact ⟨universal.x i,x_mem universal i,rfl⟩
    | b i => exact ⟨universal.y i,y_mem universal i,rfl⟩
  | const c => exact ⟨_,algebra.algebraMap_mem c,rfl⟩
  | add _ _ a b =>
    exact a.elim fun x hx => b.elim fun y hy =>
      ⟨_,algebra.add_mem hx.1 hy.1, (map_add restrict x y).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  | mul _ _ a b =>
    exact a.elim fun x hx => b.elim fun y hy =>
      ⟨_,algebra.mul_mem hx.1 hy.1, (map_mul restrict x y).trans (congrArg₂ (· * ·) hx.2 hy.2)⟩

lemma expansion {a : All} (ha : a ∈ algebra) :
    ∃ c : StdTerm →₀ F, a = ∑ i ∈ c.support, c i • atom universal i :=
  (Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show a ∈ space universal from ha)).imp fun _ h => h.symm

lemma decompose {v : G → F} (hv : Generated GroupCoordinate v) :
    ∃ c : StdTerm →₀ F, v = ∑ i ∈ c.support, c i • value i := by
  obtain ⟨a,ha,rfl⟩ := lift hv
  obtain ⟨c,rfl⟩ := expansion ha
  exact ⟨c,by simp only [map_sum,map_smul,restrict_atom]⟩

/-- Independent amplitudes for the central coordinate and for the
two rank-one leading matrices. -/
abbrev Triple := Fˣ × Fˣ × Fˣ
abbrev Amplitude := Fˣ × Triple × Triple

def Quad.lead (e : Quad) (a : Triple) : F :=
  (a.1:F)^e.len * (a.2.1:F)^(e.c+e.d) * (a.2.2:F)^(e.b+e.d)

lemma Quad.lead_mul (e : Quad) (a b : Triple) :
    e.lead (a*b) = e.lead a * e.lead b := by
  simp only [lead,Prod.fst_mul,Prod.snd_mul,Units.val_mul,mul_pow]
  ac_rfl

@[simp] lemma Quad.lead_one (e : Quad) : e.lead 1 = 1 := by simp [lead]

def leading (i : StdTerm) : Amplitude →* F where
  toFun h := (h.1:F)^i.val.1 * i.val.2.1.lead h.2.1 * i.val.2.2.lead h.2.2
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul,Prod.snd_mul,Units.val_mul,mul_zpow,Quad.lead_mul]
    ac_rfl

lemma power_inj {a b : ℤ} (h : (uniformizer:F)^a = (uniformizer:F)^b) : a = b := by
  have h₅ : ‖(uniformizer:F)‖ = (5:ℝ)⁻¹ := by
    simpa only [uniformizer,Units.val_mk0,Nat.cast_ofNat] using Padic.norm_p (p := 5)
  apply zpow_right_injective₀ (show (0:ℝ) < 5⁻¹ by norm_num) (by norm_num)
  simpa only [norm_zpow,h₅] using congrArg Norm.norm h

lemma npower_inj {a b : ℕ} (h : (uniformizer:F)^a = (uniformizer:F)^b) : a = b :=
  Int.ofNat_inj.mp (power_inj (by simpa only [zpow_natCast] using h))

lemma Quad.lead_inj {e f : Quad} (he : e.reduced) (hf : f.reduced)
    (h : ∀ x, e.lead x = f.lead x) : e = f := by
  have l : e.len = f.len := npower_inj (by simpa [lead] using h (uniformizer,1,1))
  have r : e.c + e.d = f.c + f.d := npower_inj (by simpa [lead] using h (1,uniformizer,1))
  have c : e.b + e.d = f.b + f.d := npower_inj (by simpa [lead] using h (1,1,uniformizer))
  simp only [len,reduced] at l he hf
  exact Quad.ext (by omega) (by omega) (by omega) (by omega)

theorem leading_injective : Function.Injective leading := by
  intro i j h
  have e (a : Amplitude) := DFunLike.congr_fun h a
  refine Subtype.ext (Prod.ext (power_inj ?_) (Prod.ext
    (Quad.lead_inj i.property.1 j.property.1 ?_)
    (Quad.lead_inj i.property.2 j.property.2 ?_)))
  · simpa [leading] using e (uniformizer,1,1)
  · exact fun x => by simpa [leading] using e (1,x,1)
  · exact fun x => by simpa [leading] using e (1,1,x)

theorem leading_independent :
    LinearIndependent F (fun i : StdTerm => (leading i : Amplitude → F)) :=
  (linearIndependent_monoidHom Amplitude F).comp leading leading_injective

end BKN.Five.Standard

#print axioms BKN.Five.Standard.Quad.straighten
#print axioms BKN.Five.Standard.decompose
#print axioms BKN.Five.Standard.leading_independent

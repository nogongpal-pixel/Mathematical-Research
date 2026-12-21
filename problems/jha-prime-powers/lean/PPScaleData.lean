import PPShort
import PPEvenScale
import PPHalfBlock
import PPLehmerBridge
import PPCenterUnit
namespace Four.Tower.Centre
open Finset PrimePower
variable {p : ℕ} [hp : Fact p.Prime]
def unitStep (p : ℕ) (k : R p) := 1+(p:R p)^2*k*logApprox p
def ScaleBy (p : ℕ) (x y : ℚ) (k : R p) : Prop :=
  ∃ t : ℚ, Reduced p t (unitStep p k) ∧ x=y*t

private lemma nil4' (p : ℕ) : (p:R p)^4=0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self _
omit hp in
lemma step_mul (k l : R p) :
    unitStep p (k+l)=unitStep p k*unitStep p l := by
  unfold unitStep
  linear_combination -k*l*(logApprox p)^2*(nil4' p)

omit hp in
lemma step_unit (k : R p) : IsUnit (unitStep p k) := by
  apply IsNilpotent.isUnit_one_add
  refine ⟨4,?_⟩
  rw [mul_pow,mul_pow,← pow_mul, show 2*4=4*2 by decide,pow_mul, nil4']
  simp

omit hp in
lemma step_inv (k : R p) : unitStep p (-k)=(unitStep p k)⁻¹ := by
  apply (step_unit k).mul_right_cancel
  rw [← step_mul, neg_add_cancel,ZMod.inv_mul_of_unit _ (step_unit _)]
  simp [unitStep]

theorem ScaleBy.mul {x y x' y' : ℚ} {k l : R p} (s : ScaleBy p x y k)
    (t : ScaleBy p x' y' l) : ScaleBy p (x*x') (y*y') (k+l) := by
  obtain ⟨a,ha,rfl⟩ := s
  obtain ⟨b,hb,rfl⟩ := t
  exact ⟨a*b, (step_mul k l).symm ▸ reduced_mul ha hb, by ring⟩

theorem ScaleBy.inv {x y : ℚ} {k : R p} (s : ScaleBy p x y k) :
    ScaleBy p x⁻¹ y⁻¹ (-k) := by
  obtain ⟨a,ha,rfl⟩ := s
  exact ⟨a⁻¹, (step_inv k).symm ▸ Short.red_inv ha (step_unit k), mul_inv _ _⟩

theorem scale_same (x : ℚ) : ScaleBy p x x 0 :=
  ⟨1,by simpa [unitStep] using reduced_one (p:=p), (mul_one x).symm⟩

theorem ScaleBy.pow {x y : ℚ} {k : R p} (s : ScaleBy p x y k) (n : ℕ) :
    ScaleBy p (x^n) (y^n) (n*k) := by
  induction n with
  | zero => simpa using scale_same (p:=p) 1
  | succ n ih => simpa only [pow_succ,Nat.cast_succ,add_mul,one_mul] using ih.mul s

theorem c_large (h5 : 5<p) (l : ℕ) : c p^(p*l)=unitStep p l := by
  let f (x : R p) (i : ℕ) := if i=0 then x else 0
  have hf (x : R p) : ∑ i ∈ range (p/2), f x i = x := by
    simp [f,show 0 < p/2 by omega]
  let a : Aux p (logApprox p) (f (2*logApprox p)) (f (2*(logApprox p)^2)) :=
    ⟨explicit_exp hp.out h5,by rw [hf,sub_self]; exact dvd_zero _,by rw [hf,sub_self]; exact dvd_zero _⟩
  exact large_power a l

theorem scale_E (h5 : 5<p) (r : ℕ) {b:ℚ} {k:R p} (hb : Reduced p b k) :
    ScaleBy p (E (b*(p:ℚ)^(r+2)) (p^(r+2)-1)) (E (b*(p:ℚ)^(r+1)) (p^(r+1)-1)) 0 := by
  have h := even_truncated_scale h5 (reduced_mul hb (redNat (p:=p) (p^r))) (j:=p^(r+1)) (pow_pos hp.out.pos _)
  obtain ⟨t,ht,he⟩ := h
  refine ⟨t,by simpa [unitStep] using ht,?_⟩
  push_cast at he
  convert he using 2 <;> first | ring | congr 1 <;> ring

theorem scale_D (h5 : 5<p) (r : ℕ) {b:ℚ} {k:R p} (hb : Reduced p b k) :
    ScaleBy p (E (b*(p:ℚ)^(r+2)) (half p (r+2))) (E (b*(p:ℚ)^(r+1)) (half p (r+1)))
      (-(k*(p:R p)^r)) := by
  let j := half p (r+1)
  let d := b*(p:ℚ)^r
  let u := k*(p:R p)^r
  have hd : Reduced p d u := by simpa only [d,u,Nat.cast_pow] using reduced_mul hb (redNat (p:=p) (p^r))
  obtain ⟨t,ht,he⟩ := even_full_scale h5 hd j
  let f (i:ℕ) : ℚ := 1+(p:ℚ)^2*d/((p*j+i+1:ℕ):ℚ)
  let g (i:ℕ) : R p := 1+(p:R p)^2*u*((p:R p)*j+((i:R p)+1))⁻¹
  have hg : ∏ i ∈ range (p/2),g i = unitStep p (-u) := by
    rw [show ∏ i ∈ range (p/2),g i = _ from half_block p hp.out j u (lehmer_half h5) (half_square_zero h5)]
    unfold unitStep; ring
  have hr : Reduced p (∏ i ∈ range (p/2),f i) (unitStep p (-u)) := by
    rw [← hg]
    apply redProd
    intro i hi
    have hx : ¬p ∣ p*j+i+1 := by
      rw [show p*j+i+1=p*j+(i+1) by omega,Nat.dvd_add_right (dvd_mul_right _ _)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h := reduced_mul (reduced_mul (redNat (p:=p) (p^2)) hd) (invDen _ hx)
    simpa only [f,g,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,div_eq_mul_inv,add_assoc]
      using Reduced.add hp.out (reduced_one (p:=p)) h
  refine ⟨t*(∏ i ∈ range (p/2),f i), by simpa using reduced_mul ht hr,?_⟩
  rw [split_half hp.out h5 (r+1)]
  change E _ (p*j+p/2) = E _ j * _
  have hN : b*(p:ℚ)^(r+2)=(p:ℚ)^2*d := by dsimp [d];ring
  have hN' : b*(p:ℚ)^(r+1)=(p:ℚ)*d := by dsimp [d];ring
  rw [hN,hN',E_extend,he,mul_assoc]
end Four.Tower.Centre

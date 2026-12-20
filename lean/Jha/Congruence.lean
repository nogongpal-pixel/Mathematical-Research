import Jha.CWZ
import Jha.CEdge
import Jha.CGrid
import Jha.CHarm
import Jha.CReflect
import Jha.CBoundary
import Jha.CRat

/-! Conjecture 9.5, in its original form (C) as a congruence of a rational sum. -/
namespace Jha
open Finset

/-- The sum in (C) is p-integral and its reduced numerator is divisible by p.
All divisions in the statement take place in the rational numbers. -/
theorem conjecture_9_5 (p : ℕ) (prime : p.Prime) (hp : 5 < p) :
    let s : ℚ := ∑ i ∈ range ((p-1)/2), let t := i+1
      (-1:ℚ)^t * (566*(t:ℚ)^2-445*t+89) * ((3*t).choose t : ℚ) /
        ((t:ℚ)^4 * (2*t-1) * (3*t-1) * ((2*t).choose t : ℚ)^3)
    (p:ℤ) ∣ s.num ∧ ¬p ∣ s.den := by
  letI : Fact p.Prime := ⟨prime⟩
  let m := (p-1)/2
  have hm : 2*m+1=p := by
    obtain ⟨a, ha⟩ := prime.odd_of_ne_two (by omega)
    unfold m
    omega
  have h0 : (∑ i ∈ range m, C.f p 0 (i+1)) = 0 := by
    have h (i : ℕ) (hi : i ∈ range m) := C.initial hp hm (k:=i+1) (by omega)
      (by have := mem_range.mp hi; omega)
    rw [sum_congr rfl h]
    simp only [Nat.cast_succ, ← mul_sum, C.half_four hp hm, mul_zero]
  have hs := C.grid hp (fun n k => C.f p n k) (fun n k => C.g p n k) (fun _ hn _ => C.wz hp hm hn)
    (fun _ => C.top_zero hp hm) h0 (fun _ hn => C.reflected hp hm hn)
  apply C.rational_congruence hp hm
  rw [sum_congr rfl (fun _ hi => C.boundary hp hm (mem_range.mp hi)), ← mul_sum, hs, mul_zero]

end Jha

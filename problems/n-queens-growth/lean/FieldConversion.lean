import Observable
import FieldScale
import HitRatio

/-!
# Verification of the constants in the one-step criterion

The normalization error and all four incidence errors pay for the
monitor. The deterministic inequality at time zero is proved separately.
-/
namespace QueensGreedy
open QueensGrowth QueensGeometry QueensWalk QueensSwitch
open QueensTrack (Signal Path)
variable {k M B H E a : Nat} {c : Int} {f : Density k} {p : Path} {xs : List Signal}

theorem normal_of_vertex (v : VertexEstimate f c p M a E)
    (hm : 0 < M) (tol : 8*width k^16*E ≤ M) :
    floorTerm f p.length * common f c p.length ≤ unit f * Z f c p ∧
    width k^4 * coefficient f * Z f c p ≤ ceiling f c (width k^4+1) p.length := by
  let K := k*f.D*(k-p.length)^2*common f c p.length
  have norm : K * a = coefficient f * M := coefficient_identity v.scale
  obtain ⟨low,high⟩ := normal_ratio (by unfold width; omega) tol v.low v.high
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hm
    calc
      _ = K * ((width k-1)*M) := by unfold K floorTerm; ac_rfl
      _ ≤ K * (width k*(a * Z f c p)) := Nat.mul_le_mul_left _ low
      _ = width k * (K*a) * Z f c p := by ac_rfl
      _ = _ := by rw [norm,unit]; ac_rfl
  apply Nat.le_of_mul_le_mul_right _ hm
  calc
    _ = width k^4 * (coefficient f*M) * Z f c p := by ac_rfl
    _ = K * (width k^4 * (a * Z f c p)) := by rw [← norm]; ac_rfl
    _ ≤ K * ((width k^4+1)*M) := Nat.mul_le_mul_left _ high
    _ = _ := by unfold K ceiling; ac_rfl

theorem clear_of_vertex (v : VertexEstimate f c p M a E) (hm : 0 < M)
    (tol : 8*width k^16*E ≤ M) (short : p.length < steps k) (hs : Strict f c) :
    tracking f c p = false ∧ floorTerm f p.length * common f c p.length ≤ unit f * Z f c p := by
  obtain ⟨low,high⟩ := normal_of_vertex v hm tol
  refine ⟨tracking_clear.mpr ⟨high,?_⟩,low⟩
  intro e he
  have lt := Nat.lt_of_lt_of_le short (Nat.sub_le k _)
  have hit := @hit_ratio (width k) k (k-p.length) M E a (Z f c p)
  have prim (j) (u : smallPrimary f c p M a E j) :=
    hit (X := k-p.length) (Y := 1) (P := 1)
      (h := primaryScore (moves k c p) (score f c p.length) j)
      (by unfold width; omega) (by omega) (field_reach short) hm tol v.low
      (by simp) (by decide) u
  have lab (j) (u : smallLabel f c p M a E j) :=
    hit (X := residual f c p.length j) (Y := load f c j) (P := f.D)
      (h := labelScore c (moves k c p) (score f c p.length) j)
      (by unfold width; omega) (by omega) (field_reach short) hm tol v.low
      (by rw [residual_exact f c hs lt,Nat.sub_mul]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.le_of_lt (hs j))) _)
      (Nat.le_of_lt (hs j)) u
  obtain ⟨x,y,s,t⟩ := v.free e he
  exact ⟨prim _ x,prim _ y,lab _ s,lab _ t⟩

theorem fields_of_step (bal : Balanced f c H) (hH : 0 < H) (hm : 0 < M)
    (wide : 512*fieldSize H ≤ width k^2)
    (scale : k*B = 64*fieldSize H*width k^4*M)
    (start : tracking f c [] = false ∧ floorTerm f 0 * common f c 0 ≤ unit f * Z f c [])
    (one : OneStep f c H M xs) : FieldTest f c 22 24 B xs := by
  intro p pack short oriented gate
  have lt := Nat.lt_of_lt_of_le short (Nat.sub_le k _)
  have data : FieldScale (width k) k (k-p.length) M (fieldSize H) B :=
    ⟨by unfold width; omega,by omega,by omega,Nat.sub_le _ _,field_reach short,
      Nat.mul_pos hH (Nat.pow_pos (by omega)),wide,scale⟩
  have tol : 8*width k^16*maxError xs p ≤ M := data.error gate
  obtain ⟨vertices,jump,drift⟩ := one p pack short oriented tol
  have clear : tracking f c p = false ∧
      floorTerm f p.length * common f c p.length ≤ unit f * Z f c p := by
    by_cases empty : p = []
    · subst p; exact start
    obtain ⟨_,v⟩ := vertices empty
    exact clear_of_vertex v hm tol short bal.strict
  exact ⟨clear.1,clear.2,fun g hg e he => data.jump (jump g hg e he),
    fun g hg => data.drift (drift g hg)⟩

theorem tracking_of_vertex (h : VertexInput c) : QueensGrid.Tracking c := by
  intro H hH
  obtain ⟨N,make⟩ := h H hH
  obtain ⟨J,start⟩ := starts H
  refine ⟨22,24,N+J+2^(512*fieldSize H),?_⟩
  intro k hk f bal
  have pow : 0 < 2^(512*fieldSize H) := Nat.pow_pos (by decide)
  have w : 512*fieldSize H ≤ width k :=
    Nat.le_trans ((Nat.le_log2 (by omega : k ≠ 0)).mpr (by omega)) (Nat.le_add_right _ _)
  have wide : 512*fieldSize H ≤ width k^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans w (Nat.le_mul_of_pos_right _ (by unfold width; omega))
  obtain ⟨M,B,xs,hm,hB,scale,few,small,go⟩ := make k (by omega) f bal
  exact ⟨B,xs,hB,few,small,fields_of_step bal hH hm wide scale (start k (by omega) f c bal) go⟩

#print axioms tracking_of_vertex
end QueensGreedy

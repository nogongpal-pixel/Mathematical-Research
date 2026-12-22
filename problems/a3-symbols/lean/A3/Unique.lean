import A3.Space

/-!
Uniqueness on normal words. Each pass through a low block uses vanishing
on shorter unsorted parts, so the commutators vanish in the same context.
-/

namespace A3

private def Low (n : Letter) (w : Word) : Prop := ∀ i ∈ w, i < n

private theorem lnil (n : Letter) : Low n [] := fun _ h => (List.not_mem_nil h).elim

private theorem lcons {n i : Letter} {w : Word} (hi : i < n) (hw : Low n w) :
    Low n (i :: w) :=
  fun a ha => (List.mem_cons.mp ha).elim (fun e => e.symm ▸ hi) (hw a)

private theorem lhead {n i : Letter} {w : Word} (hw : Low n (i :: w)) : i < n :=
  hw i List.mem_cons_self

private theorem ltail {n i : Letter} {w : Word} (hw : Low n (i :: w)) : Low n w :=
  fun a ha => hw a (List.mem_cons_of_mem _ ha)

private theorem lsnoc {n i : Letter} {w : Word} (hw : Low n w) (hi : i < n) :
    Low n (w ++ [i]) :=
  fun a ha => (List.mem_append.mp ha).elim (hw a) (lcons hi (lnil n) a)

private theorem shift_adj {f : SeqQ} (h : Adj f) (i : Letter) :
    Adj (fun w => f (i :: w)) := fun p q => h (i :: p) q

private theorem wrap_adj {f : SeqQ} (h : Adj f) (p q : Word) :
    Adj (fun w => f (p ++ w ++ q)) :=
  fun u v => by simpa only [List.append_assoc, List.cons_append] using h (p ++ u) (v ++ q)

private theorem swap_low {g : SeqQ} (ha : Adj g) {n i j : Fin 9} (hn : n = 4 ∨ n = 7)
    (hi : n ≤ i) (hj : j < n) (hz : ∀ t : Word, Low n t → g t = 0)
    {w : Word} (hw : Low n w) : g (i :: j :: w) = g (j :: i :: w) :=
  let x : Mat := fun a b => g (a :: b :: w)
  let h : ∀ a b : Fin 9, a < n → b < n → x a b = 0 :=
    fun a b h₁ h₂ => hz _ (lcons h₁ (lcons h₂ hw))
  sub_eq_zero.mp ((ha [] w i j (show cross i j by unfold cross Letter; omega)).trans
    (if h₁ : j < 4 then
      (act_congr i j x (fun _ _ => 0)
        (fun a b ha' hb' => h a b (by unfold Letter at *; omega) (by unfold Letter at *; omega)) h₁).trans (act_zero ..)
    else
      (act_congrX i j x (fun _ _ => 0)
        (fun a b ha' hb' => h a b (by unfold Letter at *; omega) (by unfold Letter at *; omega))
        (by unfold Letter at *; omega)).trans (act_zero ..)))

private theorem slide_low {n i : Letter} (hn : n = 4 ∨ n = 7) (hi : n ≤ i)
    {g : SeqQ} (ha : Adj g) (hz : ∀ t : Word, Low n t → g t = 0) :
    ∀ w : Word, Low n w → g (i :: w) = g (w ++ [i])
  | [], _ => rfl
  | j :: w, hw => (swap_low ha hn hi (lhead hw) hz (ltail hw)).trans
      (slide_low hn hi (shift_adj ha j) (fun _ ht => hz _ (lcons (lhead hw) ht)) w (ltail hw))

private theorem pass_low {n i : Letter} (hn : n = 4 ∨ n = 7) (hi : n ≤ i)
    {f : SeqQ} (ha : Adj f) (p q : Word)
    (hz : ∀ t : Word, Low n t → f (p ++ t ++ q) = 0)
    (w : Word) (hw : Low n w) :
    f (p ++ i :: (w ++ q)) = f (p ++ w ++ i :: q) := by
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    slide_low hn hi (wrap_adj ha p q) hz w hw

/-- After a word in 1,2 the next letter cannot be 3,7,8. -/
private def Blocked (g : SeqQ) : Prop :=
  (∀ v, g (3 :: v) = 0) ∧ (∀ v, g (7 :: v) = 0) ∧ (∀ v, g (8 :: v) = 0)

private theorem propagate {g : SeqQ} (ha : Adj g) (hb : Blocked g)
    (i : Letter) (hi : i = 1 ∨ i = 2) :
    Blocked (fun w => g (i :: w)) :=
  let h3 : ∀ v, g (i :: 3 :: v) = 0 := fun v => hi.elim
    (fun e => e.symm ▸ (show g (1 :: 3 :: v) = 0 by
      simpa [act, br, hb.1, hb.2.2] using ha [] v 8 3 (.inl ⟨by decide, by decide⟩)))
    (fun e => e.symm ▸ (show g (2 :: 3 :: v) = 0 by
      simpa [act, br, hb.1, hb.2.1] using ha [] v 7 3 (.inl ⟨by decide, by decide⟩)))
  ⟨h3, fun v => by
    rcases hi with rfl | rfl
    · simpa [act, hb.2.1] using ha [] v 7 1 (.inl ⟨by decide, by decide⟩)
    · simpa [act, br, hb.2.1, hb.1, h3] using ha [] v 7 2 (.inl ⟨by decide, by decide⟩), fun v => by
    rcases hi with rfl | rfl
    · simpa [act, br, hb.2.2, hb.1, h3] using ha [] v 8 1 (.inl ⟨by decide, by decide⟩)
    · simpa [act, hb.2.2] using ha [] v 8 2 (.inl ⟨by decide, by decide⟩)⟩

private theorem extendY {x : Word} (hx : tailY x) :
    ∀ y : Word, Low 4 y → tailY (y ++ x)
  | [], _ => hx
  | i :: w, hw =>
    let hi : i < 4 := lhead hw
    Or.inl ⟨by omega, extendY hx w (ltail hw)⟩

private theorem extendR {x : Word} (hr : tailR x) (hy : tailY x) {g : SeqQ}
    (ha : Adj g) (hb : Blocked g) :
    ∀ y : Word, Low 4 y → tailR (y ++ x) ∨ g (y ++ x) = 0
  | [], _ => Or.inl hr
  | i :: w, hw =>
    let hi : i < 4 := lhead hw
    let hm : i = 1 ∨ i = 2 → tailR (w ++ x) ∨ g (i :: (w ++ x)) = 0 :=
      fun h => extendR hr hy (shift_adj ha i) (propagate ha hb i h) w (ltail hw)
    (show i = 0 ∨ (i = 1 ∨ i = 2) ∨ i = 3 by omega).elim
      (fun h => .inl (.inr (.inl ⟨h, extendY hy w (ltail hw)⟩)))
      (fun h => h.elim (fun e => (hm e).imp (fun t => .inl ⟨e,t⟩) id)
        (fun e => .inr (e.symm ▸ hb.1 (w ++ x))))

private theorem normal_start {f : SeqQ} (hf : Admissible f) (hz : ∀ w, Normal w → f w = 0)
    {x : Word} (hn : Normal x) (hr : tailR x) (hy : tailY x) :
    ∀ y : Word, Low 4 y → f (y ++ x) = 0
  | [], _ => hz x hn
  | i :: w, hw =>
    let hi : i < 4 := lhead hw
    let h0 : Blocked f :=
      ⟨hf.2 3 (by decide) (by decide) (by decide),
       hf.2 7 (by decide) (by decide) (by decide),
       hf.2 8 (by decide) (by decide) (by decide)⟩
    if he : i = 2 then
      (extendR hr hy (shift_adj hf.1 i) (propagate hf.1 h0 i (.inr he)) w (ltail hw)).elim
        (fun ht => hz _ (.inl ⟨he,ht⟩)) id
    else hf.2 i he (by unfold Letter; omega) (by unfold Letter; omega) _


private theorem sorted_zero {f : SeqQ} (hf : Admissible f) (hz : ∀ w, Normal w → f w = 0) :
    ∀ x : Word, tailX x → ∀ y : Word, Low 4 y → f (y ++ x) = 0
  | [], _ => normal_start hf hz (x := []) trivial trivial trivial
  | i :: x, hx =>
    let hx' : (i = 4 ∨ i = 5 ∨ i = 6) ∧ tailX x := hx
    hx'.1.elim
      (fun e y hy =>
        (pass_low (.inl rfl) (le_of_eq e.symm) hf.1 [] x
          (sorted_zero hf hz x hx'.2) y hy).symm.trans
          (hf.2 i (by unfold Letter; omega) (by unfold Letter; omega) (by unfold Letter; omega) _))
      (fun h => normal_start hf hz (x := i :: x) (.inr ⟨h, hx'.2⟩)
        (.inr (.inr ⟨h, hx'.2⟩)) (.inr ⟨h, hx'.2⟩))

private theorem unsorted_zero {f : SeqQ} (hf : Admissible f) (hz : ∀ w, Normal w → f w = 0)
    (p : Word) : Low 7 p → ∀ x, tailX x → ∀ y, Low 4 y → f (p ++ y ++ x) = 0 :=
  List.reverseRecOn (motive := fun p : Word =>
    Low 7 p → ∀ x, tailX x → ∀ y, Low 4 y → f (p ++ y ++ x) = 0) p
    (fun _ => sorted_zero hf hz)
    (fun r i ih hp x hx y hy =>
      let hr : Low 7 r := fun _ ha => hp _ (List.mem_append_left _ ha)
      let hi : i < 7 := hp i (List.mem_append_right _ List.mem_cons_self)
      let h : f (r ++ i :: (y ++ x)) = 0 :=
        if he : i < 4 then by
          simpa only [List.append_assoc, List.cons_append] using ih hr x hx (i :: y) (lcons he hy)
        else
          (pass_low (.inl rfl) (le_of_not_gt he) hf.1 r x (ih hr x hx) y hy).trans
            (ih hr (i :: x) ⟨by unfold Letter at *; omega, hx⟩ y hy)
      by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h)

private theorem all_zero {f : SeqQ} (hf : Admissible f) (hz : ∀ w, Normal w → f w = 0) :
    ∀ v p : Word, Low 7 p → f (p ++ v) = 0
  | [], p, hp => by simpa using unsorted_zero hf hz p hp [] trivial [] (lnil 4)
  | i :: v, p, hp =>
    if hi : i < 7 then by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        all_zero hf hz v (p ++ [i]) (lsnoc hp hi)
    else
      (pass_low (.inr rfl) (le_of_not_gt hi) hf.1 [] v (all_zero hf hz v) p hp).symm.trans
        (hf.2 i (by unfold Letter at *; omega) (by unfold Letter at *; omega)
          (by unfold Letter at *; omega) _)

/-- An admissible symbol is uniquely determined by its normal-word coefficients. -/
theorem unique_normal : ∀ f ∈ space, (∀ w, Normal w → f w = 0) → f = 0 :=
  fun _ hf hz => funext (fun v => all_zero hf hz v [] (lnil 7))

end A3

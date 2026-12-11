import PaletteNumeric

/-! Каждая ветвь либо включает 31, либо имеет ненулевой зазор и все дети так же проверены.
Обобщение обработки границ из PaletteTiles.lean на дополнительное локальное условие остановки. -/

namespace Force31

open PaletteClosed

abbrev D : Nat := 340282366920938463463374607431768211456

def hit31 (s : SearchState) : Bool := s.opens.contains 31

inductive Accept : SearchState → Prop where
  | found (s : SearchState) (h : hit31 s = true) : Accept s
  | node (s : SearchState) (margin_pos : margin 6561 4096 D s ≠ 0)
      (subs : ∀ y ∈ children 6561 4096 D s, Accept (push s y)) : Accept s

private theorem nat_value {α : Type} (n : Nat) (f : Nat → α) : withNat n f = f n := by cases n <;> rfl
private theorem list_value {α : Type} (xs : List Nat) (f : List Nat → α) : withNats xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change withNat x (fun y ↦ withNats xs (fun ys ↦ f (y::ys))) = _
    rw [nat_value, ih]
private theorem state_value {α : Type} (s : SearchState) (f : SearchState → α) : withState s f = f s := by
  cases s; simp [withState, nat_value, list_value]
private theorem layer_value (K H D : Nat) (s : SearchState) (f : List Nat → Bool) :
    withLayer K H D s f = if margin K H D s = 0 then false else f (children K H D s) := by
  by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
    simp only [withLayer, nat_value, list_value, children, nextCap, nextLo, marginWeight,
      margin, gap, crossA, crossX, hm, if_true, if_false]
private theorem replay_step (skip : SearchState → Bool) (n : Nat) (s : SearchState) :
    replay4 skip (n+1) s = if skip s then true else if margin 6561 4096 D s=0 then false else
      (children 6561 4096 D s).all (fun y ↦ replay4 skip n (push s y)) := by
  change withState s (fun st ↦ if skip st then true else withLayer 6561 4096 D st
    (fun ys ↦ ys.all (fun y ↦ replay4 skip n (push st y)))) = _
  rw [state_value, layer_value]

def known (roots : List SearchState) (s : SearchState) : Bool :=
  roots.any (fun q ↦ Nat.beq s.lo q.lo && decide (s=q))

private theorem known_mem {roots : List SearchState} {s : SearchState} (h : known roots s = true) :
    s ∈ roots := by
  have h' := List.any_eq_true.mp h
  obtain ⟨x,hx,he⟩ := h'
  have eq : s=x := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
  simpa only [eq] using hx

def RootsDone (roots : List SearchState) : Prop := ∀ s ∈ roots, Accept s

theorem emptyDone : RootsDone [] := by intro s hs; cases hs

theorem consDone {s : SearchState} {xs : List SearchState} (ok : Accept s) (rest : RootsDone xs) :
    RootsDone (s::xs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact ok
  · exact rest t ht

def stop (roots : List SearchState) (s : SearchState) : Bool := hit31 s || known roots s

private theorem finish {roots : List SearchState} (done : RootsDone roots) {s : SearchState}
    (h : stop roots s = true) : Accept s := by
  rcases Bool.or_eq_true_iff.mp h with yes | marked
  · exact Accept.found s yes
  · exact done s (known_mem marked)

theorem checkTile {roots : List SearchState} (done : RootsDone roots) (n : Nat) (s : SearchState)
    (check : replay4 (stop roots) n s = true) : Accept s := by
  induction n generalizing s with
  | zero => exact finish done check
  | succ n ih =>
    by_cases hit : stop roots s = true
    · exact finish done hit
    · have no : stop roots s = false := Bool.eq_false_iff.mpr hit
      rw [replay_step] at check
      simp only [no, Bool.false_eq_true, if_false] at check
      split at check
      next => contradiction
      next hm =>
        apply Accept.node s hm
        intro y hy
        exact ih (push s y) (List.all_eq_true.mp check y hy)

end Force31

#print axioms Force31.checkTile

import PaletteNumeric

/-! Закрытые числовые состояния и их склейка в Std без повторного исполнения поддерева. -/

namespace PaletteTiles

open PaletteClosed

abbrev D : Nat := 340282366920938463463374607431768211456

inductive Closed : SearchState → Prop where
  | node (s : SearchState) (margin_pos : margin 6561 4096 D s ≠ 0)
      (subs : ∀ y ∈ children 6561 4096 D s, Closed (push s y)) : Closed s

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

def AllClosed (roots : List SearchState) : Prop := ∀ s ∈ roots, Closed s

theorem noneClosed : AllClosed [] := by intro s h; cases h

theorem addClosed {q : SearchState} {qs : List SearchState} (hq : Closed q) (hqs : AllClosed qs) :
    AllClosed (q::qs) := by
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · exact hq
  · exact hqs s h

theorem closeTile {roots : List SearchState} (done : AllClosed roots) (n : Nat) (s : SearchState)
    (check : replay4 (known roots) n s = true) : Closed s := by
  induction n generalizing s with
  | zero => exact done s (known_mem check)
  | succ n ih =>
    by_cases hit : known roots s = true
    · exact done s (known_mem hit)
    · have no : known roots s = false := Bool.eq_false_iff.mpr hit
      rw [replay_step] at check
      simp only [no, Bool.false_eq_true, if_false] at check
      split at check
      next => contradiction
      next hm =>
        apply Closed.node s hm
        intro y hy
        exact ih (push s y) (List.all_eq_true.mp check y hy)

end PaletteTiles

#print axioms PaletteTiles.closeTile

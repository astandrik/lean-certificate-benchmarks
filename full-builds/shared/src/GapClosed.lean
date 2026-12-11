import EarlyGapNumbers
import HintedCore

/-! Числовая проверка дерева с уточнённой оценкой первого ребра. -/

namespace GapClosed

open PaletteClosed

inductive Closed (keep : Nat → Bool) (K H D : Nat) : SearchState → Prop where
  | node (s : SearchState) (margin_pos : margin K H D s ≠ 0)
      (subs : ∀ y ∈ EarlyGapNumbers.childrenWith keep K H D s, Closed keep K H D (push s y)) :
      Closed keep K H D s

def withLayer (keep : Nat → Bool) (K H D : Nat) (s : SearchState) (cont : List Nat → Bool) : Bool :=
  withNat (K*s.den) fun a ↦ withNat (H*s.num) fun x ↦
  withNat (a-x) fun diff ↦ withNat (diff*D-a) fun mg ↦
  if mg=0 then false else
  withNat (a*(D-1)) fun wt ↦ withNat (max s.lo (x/diff+1)) fun lo ↦
  withNat ((2*(s.opens.length+s.budget)+4)*wt/mg) fun cap ↦
  withNats (candidatesWith keep s.opens s.budget lo cap) fun xs ↦
  withNat (EarlyGapNumbers.proposeCut s.opens s.budget lo cap mg wt xs) fun cut ↦
  withNats (EarlyGapNumbers.pruneAt s.opens s.budget lo cap mg wt cut xs) cont

def replay (keep : Nat → Bool) (K H D : Nat) (skip : SearchState → Bool) (fuel : Nat) : SearchState → Bool :=
  Nat.rec (motive := fun _ ↦ SearchState → Bool) skip
    (fun _ rec s ↦ withState s fun st ↦ if skip st then true else
      withLayer keep K H D st fun ys ↦ ys.all (fun y ↦ rec (push st y))) fuel

private theorem layer_value (keep : Nat → Bool) (K H D : Nat) (s : SearchState) (f : List Nat → Bool) :
    withLayer keep K H D s f =
      if margin K H D s = 0 then false else f (EarlyGapNumbers.childrenWith keep K H D s) := by
  by_cases hm : (K*s.den-H*s.num)*D-K*s.den=0 <;>
    simp only [withLayer, HintedCore.nat_value, HintedCore.list_value, EarlyGapNumbers.childrenWith,
      nextCap, nextLo, marginWeight, margin, gap, crossA, crossX, hm, if_true, if_false]

private theorem replay_step (keep : Nat → Bool) (K H D : Nat) (skip : SearchState → Bool) (n : Nat)
    (s : SearchState) :
    replay keep K H D skip (n+1) s = if skip s then true else if margin K H D s = 0 then false else
      (EarlyGapNumbers.childrenWith keep K H D s).all (fun y ↦ replay keep K H D skip n (push s y)) := by
  change withState s (fun st ↦ if skip st then true else withLayer keep K H D st
    (fun ys ↦ ys.all (fun y ↦ replay keep K H D skip n (push st y)))) = _
  rw [HintedCore.state_value, layer_value]

private theorem known_mem {roots : List SearchState} {s : SearchState}
    (h : PaletteTiles.known roots s = true) : s ∈ roots := by
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  have eq : s=q := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
  simpa only [eq] using hq

def AllClosed (keep : Nat → Bool) (K H D : Nat) (roots : List SearchState) : Prop :=
  ∀ s ∈ roots, Closed keep K H D s

theorem noneClosed (keep : Nat → Bool) (K H D : Nat) : AllClosed keep K H D [] := by
  intro s h
  cases h

theorem addClosed {keep : Nat → Bool} {K H D : Nat} {q : SearchState} {qs : List SearchState}
    (hq : Closed keep K H D q) (hqs : AllClosed keep K H D qs) : AllClosed keep K H D (q::qs) := by
  intro s h
  rcases List.mem_cons.mp h with rfl | h
  · exact hq
  · exact hqs s h

theorem closeTile {keep : Nat → Bool} {K H D : Nat} {roots : List SearchState}
    (done : AllClosed keep K H D roots) (n : Nat) (s : SearchState)
    (check : replay keep K H D (PaletteTiles.known roots) n s = true) : Closed keep K H D s := by
  induction n generalizing s with
  | zero => exact done s (known_mem check)
  | succ n ih =>
    by_cases hit : PaletteTiles.known roots s = true
    · exact done s (known_mem hit)
    · have no : PaletteTiles.known roots s = false := Bool.eq_false_iff.mpr hit
      rw [replay_step] at check
      simp only [no, Bool.false_eq_true, if_false] at check
      split at check
      next => contradiction
      next hm =>
        apply Closed.node s hm
        intro y hy
        exact ih (push s y) (List.all_eq_true.mp check y hy)

end GapClosed

#print axioms GapClosed.closeTile

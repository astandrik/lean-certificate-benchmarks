import FilteredGapNumbers
import HintedCore

/-! Числовой сертификат дерева с усиленным отсечением и доказуемыми границами. -/
namespace FilteredGapReplay

open PaletteClosed

inductive Closed (bounds : List SearchState) (candidateKeep parentKeep : Nat → Bool)
    (parentFuel K H D : Nat) : SearchState → Prop where
  | boundary (s : SearchState) (member : s ∈ bounds) :
      Closed bounds candidateKeep parentKeep parentFuel K H D s
  | node (s : SearchState) (positive : margin K H D s ≠ 0)
      (children : ∀ q ∈ FilteredGapNumbers.childrenWith candidateKeep parentKeep parentFuel K H D s,
        Closed bounds candidateKeep parentKeep parentFuel K H D (push s q)) :
      Closed bounds candidateKeep parentKeep parentFuel K H D s

def withLayer (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat) (s : SearchState)
    (cont : List Nat → Bool) : Bool :=
  withNat (K * s.den) fun a ↦ withNat (H * s.num) fun x ↦
  withNat (a - x) fun gap ↦ withNat (gap * D - a) fun mg ↦
  if mg = 0 then false else
  withNat (a * (D - 1)) fun wt ↦ withNat (max s.lo (x / gap + 1)) fun lo ↦
  withNat ((2 * (s.opens.length + s.budget) + 4) * wt / mg) fun cap ↦
  withNats (candidatesWith candidateKeep s.opens s.budget lo cap) fun xs ↦
  let price := FilteredFirstEdge.price parentKeep parentFuel
  withNat (FilteredGapNumbers.proposeCut price s.opens s.budget lo cap mg wt xs) fun cut ↦
  withNats (FilteredGapNumbers.pruneAt price s.opens s.budget cap mg wt cut xs) cont

private theorem layer_value (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (s : SearchState) (cont : List Nat → Bool) :
    withLayer candidateKeep parentKeep parentFuel K H D s cont =
      if margin K H D s = 0 then false
      else cont (FilteredGapNumbers.childrenWith candidateKeep parentKeep parentFuel K H D s) := by
  by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
    simp only [withLayer, HintedCore.nat_value, HintedCore.list_value, FilteredGapNumbers.childrenWith,
      nextCap, nextLo, marginWeight, margin, gap, crossA, crossX, hm, if_true, if_false]

def replay (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (skip : SearchState → Bool) (fuel : Nat) : SearchState → Bool :=
  Nat.rec (motive := fun _ ↦ SearchState → Bool) skip
    (fun _ rec s ↦ withState s fun state ↦ if skip state then true else
      withLayer candidateKeep parentKeep parentFuel K H D state fun children ↦
        children.all (fun q ↦ rec (push state q))) fuel

private theorem replay_step (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (skip : SearchState → Bool) (fuel : Nat) (s : SearchState) :
    replay candidateKeep parentKeep parentFuel K H D skip (fuel + 1) s =
      if skip s then true else if margin K H D s = 0 then false else
        (FilteredGapNumbers.childrenWith candidateKeep parentKeep parentFuel K H D s).all
          (fun q ↦ replay candidateKeep parentKeep parentFuel K H D skip fuel (push s q)) := by
  change withState s (fun state ↦ if skip state then true else
    withLayer candidateKeep parentKeep parentFuel K H D state
      (fun children ↦ children.all fun q ↦
        replay candidateKeep parentKeep parentFuel K H D skip fuel (push state q))) = _
  rw [HintedCore.state_value, layer_value]

private theorem known_mem {roots : List SearchState} {s : SearchState}
    (found : PaletteTiles.known roots s = true) : s ∈ roots := by
  obtain ⟨q, hq, eq⟩ := List.any_eq_true.mp found
  have same : s = q := of_decide_eq_true (Bool.and_eq_true_iff.mp eq).2
  simpa only [same] using hq

abbrev AllClosed (bounds : List SearchState) (candidateKeep parentKeep : Nat → Bool)
    (parentFuel K H D : Nat) (roots : List SearchState) : Prop :=
  ∀ s ∈ roots, Closed bounds candidateKeep parentKeep parentFuel K H D s

theorem noneClosed (bounds : List SearchState) (candidateKeep parentKeep : Nat → Bool)
    (parentFuel K H D : Nat) : AllClosed bounds candidateKeep parentKeep parentFuel K H D [] := by
  intro s member
  cases member

theorem addClosed {bounds roots : List SearchState} {s : SearchState}
    {candidateKeep parentKeep : Nat → Bool} {parentFuel K H D : Nat}
    (checked : Closed bounds candidateKeep parentKeep parentFuel K H D s)
    (others : AllClosed bounds candidateKeep parentKeep parentFuel K H D roots) :
    AllClosed bounds candidateKeep parentKeep parentFuel K H D (s :: roots) := by
  intro t member
  rcases List.mem_cons.mp member with rfl | rest
  · exact checked
  · exact others t rest

theorem closeTile {bounds roots : List SearchState} {candidateKeep parentKeep : Nat → Bool}
    {parentFuel K H D : Nat} (done : AllClosed bounds candidateKeep parentKeep parentFuel K H D roots)
    (fuel : Nat) (s : SearchState)
    (check : replay candidateKeep parentKeep parentFuel K H D (PaletteTiles.known roots) fuel s = true) :
    Closed bounds candidateKeep parentKeep parentFuel K H D s := by
  induction fuel generalizing s with
  | zero => exact done s (known_mem check)
  | succ fuel ih =>
    by_cases hit : PaletteTiles.known roots s = true
    · exact done s (known_mem hit)
    · have missed : PaletteTiles.known roots s = false := Bool.eq_false_iff.mpr hit
      rw [replay_step] at check
      simp only [missed, Bool.false_eq_true, if_false] at check
      split at check
      next => contradiction
      next positive =>
        apply Closed.node s positive
        intro q member
        exact ih (push s q) (List.all_eq_true.mp check q member)

end FilteredGapReplay

#print axioms FilteredGapReplay.closeTile

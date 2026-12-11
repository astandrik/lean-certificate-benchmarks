import FilteredGapReplay

/-! Проверка дерева с указанным порогом отсечения. -/
namespace GuidedGapReplay

open PaletteClosed

inductive Guide where
  | boundary
  | node (cut : Option Nat) (children : List Guide)

def labels (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (s : SearchState) (cut : Option Nat) : List Nat :=
  let cap := nextCap K H D s
  let xs := candidatesWith candidateKeep s.opens s.budget (nextLo K H s) cap
  match cut with
  | none => xs
  | some q => FilteredGapNumbers.pruneAt (FilteredFirstEdge.price parentKeep fuel)
      s.opens s.budget cap (margin K H D s) (marginWeight K D s) q xs

def withLayer (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat) (s : SearchState)
    (cut : Option Nat) (cont : List Nat → Bool) : Bool :=
  withNat (K * s.den) fun a ↦ withNat (H * s.num) fun x ↦
  withNat (a - x) fun gap ↦ withNat (gap * D - a) fun mg ↦
  if mg = 0 then false else
  withNat (a * (D - 1)) fun wt ↦ withNat (max s.lo (x / gap + 1)) fun lo ↦
  withNat ((2 * (s.opens.length + s.budget) + 4) * wt / mg) fun cap ↦
  withNats (candidatesWith candidateKeep s.opens s.budget lo cap) fun xs ↦
  match cut with
  | none => cont xs
  | some q => withNats (FilteredGapNumbers.pruneAt (FilteredFirstEdge.price parentKeep fuel)
      s.opens s.budget cap mg wt q xs) cont

private theorem layer_value (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (s : SearchState) (cut : Option Nat) (cont : List Nat → Bool) :
    withLayer candidateKeep parentKeep fuel K H D s cut cont =
      if margin K H D s = 0 then false
      else cont (labels candidateKeep parentKeep fuel K H D s cut) := by
  by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;> cases cut <;>
    simp only [withLayer, HintedCore.nat_value, HintedCore.list_value, labels, nextCap,
      nextLo, marginWeight, margin, gap, crossA, crossX, hm, if_true, if_false]

def checkChildren (check : Nat → Guide → Bool) : List Nat → List Guide → Bool
  | [], [] => true
  | q :: qs, guide :: rest => check q guide && checkChildren check qs rest
  | _, _ => false

private theorem checked_child {check : Nat → Guide → Bool} {qs : List Nat} {gs : List Guide}
    (verified : checkChildren check qs gs = true) {q : Nat} (member : q ∈ qs) :
    ∃ guide, check q guide = true := by
  induction qs generalizing gs with
  | nil => cases member
  | cons first rest ih =>
    cases gs with
    | nil => simp [checkChildren] at verified
    | cons guide guides =>
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp verified
      rcases List.mem_cons.mp member with rfl | contained
      · exact ⟨guide, head⟩
      · exact ih tail contained

def replay (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (roots : List SearchState) (fuel : Nat) : SearchState → Guide → Bool :=
  Nat.rec (motive := fun _ ↦ SearchState → Guide → Bool)
    (fun s guide ↦ match guide with
      | .boundary => PaletteTiles.known roots s
      | .node _ _ => false)
    (fun _ recur s guide ↦ match guide with
      | .boundary => PaletteTiles.known roots s
      | .node cut children => withState s fun state ↦
        withLayer candidateKeep parentKeep parentFuel K H D state cut fun qs ↦
          checkChildren (fun q next ↦ recur (push state q) next) qs children) fuel

inductive Closed (bounds : List SearchState) (candidateKeep parentKeep : Nat → Bool)
    (parentFuel K H D : Nat) : SearchState → Prop where
  | boundary (s : SearchState) (member : s ∈ bounds) :
      Closed bounds candidateKeep parentKeep parentFuel K H D s
  | node (s : SearchState) (cut : Option Nat) (positive : margin K H D s ≠ 0)
      (children : ∀ q ∈ labels candidateKeep parentKeep parentFuel K H D s cut,
        Closed bounds candidateKeep parentKeep parentFuel K H D (push s q)) :
      Closed bounds candidateKeep parentKeep parentFuel K H D s

theorem of_direct {bounds : List SearchState} {candidateKeep parentKeep : Nat → Bool}
    {parentFuel K H D : Nat} {s : SearchState}
    (closed : FilteredGapReplay.Closed bounds candidateKeep parentKeep parentFuel K H D s) :
    Closed bounds candidateKeep parentKeep parentFuel K H D s := by
  induction closed with
  | boundary s found => exact .boundary s found
  | node s positive _ ih =>
    let cut := FilteredGapNumbers.proposeCut (FilteredFirstEdge.price parentKeep parentFuel)
      s.opens s.budget (nextLo K H s) (nextCap K H D s) (margin K H D s)
      (marginWeight K D s)
      (candidatesWith candidateKeep s.opens s.budget (nextLo K H s) (nextCap K H D s))
    exact .node s (some cut) positive ih

private theorem known_mem {roots : List SearchState} {s : SearchState}
    (found : PaletteTiles.known roots s = true) : s ∈ roots := by
  obtain ⟨r, hr, eq⟩ := List.any_eq_true.mp found
  have same : s = r := of_decide_eq_true (Bool.and_eq_true_iff.mp eq).2
  simpa only [same] using hr

theorem closeTile {bounds roots : List SearchState} {candidateKeep parentKeep : Nat → Bool}
    {parentFuel K H D : Nat}
    (done : ∀ t ∈ roots, Closed bounds candidateKeep parentKeep parentFuel K H D t)
    (fuel : Nat) (s : SearchState) (guide : Guide)
    (check : replay candidateKeep parentKeep parentFuel K H D roots fuel s guide = true) :
    Closed bounds candidateKeep parentKeep parentFuel K H D s := by
  induction fuel generalizing s guide with
  | zero =>
    cases guide with
    | boundary => exact done s (known_mem check)
    | node => cases check
  | succ fuel ih =>
    cases guide with
    | boundary => exact done s (known_mem check)
    | node cut children =>
      change withState s (fun state ↦ withLayer candidateKeep parentKeep parentFuel K H D state cut
        (fun qs ↦ checkChildren (fun q next ↦
          replay candidateKeep parentKeep parentFuel K H D roots fuel (push state q) next)
          qs children)) = true at check
      rw [HintedCore.state_value, layer_value] at check
      split at check
      next => contradiction
      next positive =>
        apply Closed.node s cut positive
        intro q member
        obtain ⟨next, verified⟩ := checked_child check member
        exact ih (push s q) next verified

end GuidedGapReplay

#print axioms GuidedGapReplay.of_direct
#print axioms GuidedGapReplay.closeTile

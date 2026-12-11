import GuidedGapReplay
import ProgressionPruning
import RestrictedTipProgression

/-! Дерево с проверяемым отсечением части продолжений по прогрессиям. -/
namespace ProgressionCutReplay

open PaletteClosed

inductive Mode where
  | ordinary (cut : Option Nat)
  | progression (cut : Nat)

inductive Guide where
  | boundary
  | node (mode : Mode) (children : List Guide)

def base (cap label : Nat) : Nat :=
  tipCharge (RestrictedTipProgression.lower
    (RestrictedTipProgression.budgetZero TipProgression.smallFactors) 8 cap (2 * label))

def upper (price : Nat → Nat) (labels : List Nat) (cap cut : Nat) (raw : List Nat) : Nat :=
  let table := ProgressionPruning.priceTable price cut raw
  (labels.map (fun c ↦ FilteredGapNumbers.slotCap labels c (base cap c) table)).sum + suffixMer cut

def choices (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (state : SearchState) (mode : Mode) : Option (List Nat) :=
  match mode with
  | .ordinary cut => some (GuidedGapReplay.labels candidateKeep parentKeep parentFuel K H D state cut)
  | .progression cut =>
    let cap := nextCap K H D state
    let raw := candidatesWith candidateKeep state.opens state.budget (nextLo K H state) cap
    if state.budget = 0 ∧
        upper (FilteredFirstEdge.price parentKeep parentFuel) state.opens cap cut raw * marginWeight K D state <
          margin K H D state * suffixScale
      then some (raw.filter (fun q ↦ q < cut))
      else none

def withLayer (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (state : SearchState) (mode : Mode) (accept : List Nat → Bool) : Bool :=
  match mode with
  | .ordinary cut => GuidedGapReplay.withLayer candidateKeep parentKeep parentFuel K H D state cut accept
  | .progression cut =>
    if state.budget = 0 then
      withNat (K * state.den) fun a ↦ withNat (H * state.num) fun x ↦
      withNat (a - x) fun gap ↦ withNat (gap * D - a) fun mg ↦
      if mg = 0 then false else
      withNat (a * (D - 1)) fun wt ↦ withNat (max state.lo (x / gap + 1)) fun lo ↦
      withNat ((2 * (state.opens.length + state.budget) + 4) * wt / mg) fun cap ↦
      withNats (candidatesWith candidateKeep state.opens state.budget lo cap) fun raw ↦
        if upper (FilteredFirstEdge.price parentKeep parentFuel) state.opens cap cut raw * wt < mg * suffixScale
          then withNats (raw.filter (fun q ↦ q < cut)) accept
          else false
    else false

private theorem layer_value (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (s : SearchState) (mode : Mode) (accept : List Nat → Bool) :
    withLayer candidateKeep parentKeep parentFuel K H D s mode accept =
      if margin K H D s = 0 then false else
        ((choices candidateKeep parentKeep parentFuel K H D s mode).map accept).getD false := by
  cases mode with
  | ordinary cut =>
    by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;> cases cut <;>
      simp only [withLayer, choices, GuidedGapReplay.withLayer, GuidedGapReplay.labels,
        HintedCore.nat_value, HintedCore.list_value, nextCap, nextLo, marginWeight, margin,
        gap, crossA, crossX, hm, if_true, if_false, Option.map_some, Option.getD_some]
  | progression cut =>
    by_cases hb : s.budget = 0 <;> by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
      simp [withLayer, choices, HintedCore.nat_value, HintedCore.list_value, nextCap, nextLo,
        marginWeight, margin, gap, crossA, crossX, hb, hm]
    split <;> simp_all
    intro too_small
    omega

def checkChildren (check : Nat → Guide → Bool) : List Nat → List Guide → Bool
  | [], [] => true
  | q :: qs, guide :: rest => check q guide && checkChildren check qs rest
  | _, _ => false

def replay (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat)
    (roots : List SearchState) (fuel : Nat) : SearchState → Guide → Bool :=
  Nat.rec (motive := fun _ ↦ SearchState → Guide → Bool)
    (fun state guide ↦ match guide with
      | .boundary => PaletteTiles.known roots state
      | .node _ _ => false)
    (fun _ recur state guide ↦ match guide with
      | .boundary => PaletteTiles.known roots state
      | .node mode children => withState state fun s ↦
        withLayer candidateKeep parentKeep parentFuel K H D s mode fun qs ↦
          checkChildren (fun q next ↦ recur (push s q) next) qs children) fuel

inductive Closed (bounds : List SearchState) (candidateKeep parentKeep : Nat → Bool)
    (parentFuel K H D : Nat) : SearchState → Prop where
  | known (state : SearchState) (member : state ∈ bounds) :
      Closed bounds candidateKeep parentKeep parentFuel K H D state
  | node (state : SearchState) (mode : Mode) (qs : List Nat) (positive : margin K H D state ≠ 0)
      (selected : choices candidateKeep parentKeep parentFuel K H D state mode = some qs)
      (children : ∀ q ∈ qs, Closed bounds candidateKeep parentKeep parentFuel K H D (push state q)) :
      Closed bounds candidateKeep parentKeep parentFuel K H D state

private theorem known_mem {roots : List SearchState} {s : SearchState}
    (found : PaletteTiles.known roots s = true) : s ∈ roots := by
  obtain ⟨r, hr, eq⟩ := List.any_eq_true.mp found
  have same : s = r := of_decide_eq_true (Bool.and_eq_true_iff.mp eq).2
  simpa only [same] using hr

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

theorem closeTile {bounds roots : List SearchState} {candidateKeep parentKeep : Nat → Bool}
    {parentFuel K H D : Nat}
    (done : ∀ t ∈ roots, Closed bounds candidateKeep parentKeep parentFuel K H D t)
    (fuel : Nat) (s : SearchState) (guide : Guide)
    (checked : replay candidateKeep parentKeep parentFuel K H D roots fuel s guide = true) :
    Closed bounds candidateKeep parentKeep parentFuel K H D s := by
  induction fuel generalizing s guide with
  | zero =>
    cases guide with
    | boundary => exact done s (known_mem checked)
    | node => cases checked
  | succ fuel ih =>
    cases guide with
    | boundary => exact done s (known_mem checked)
    | node mode children =>
      change withState s (fun state ↦ withLayer candidateKeep parentKeep parentFuel K H D state mode
        (fun qs ↦ checkChildren (fun q next ↦
          replay candidateKeep parentKeep parentFuel K H D roots fuel (push state q) next)
          qs children)) = true at checked
      rw [HintedCore.state_value, layer_value] at checked
      split at checked
      next => contradiction
      next positive =>
        cases selected : choices candidateKeep parentKeep parentFuel K H D s mode with
        | none => simp [selected] at checked
        | some qs =>
          simp only [selected, Option.map_some, Option.getD_some] at checked
          apply Closed.node s mode qs positive selected
          intro q member
          obtain ⟨next, verified⟩ := checked_child checked member
          exact ih (push s q) next verified

end ProgressionCutReplay

#print axioms ProgressionCutReplay.closeTile

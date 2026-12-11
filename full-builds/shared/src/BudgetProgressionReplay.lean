import BudgetProgression

/-! Проверка деревьев, где часть продолжений отсекается при положительном бюджете. -/
namespace BudgetProgressionReplay

open PaletteClosed

inductive Mode where
  | standard (mode : ProgressionCutReplay.Mode)
  | budget (cut : Nat)

inductive Guide where
  | boundary
  | node (mode : Mode) (children : List Guide)

def choices (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (s : SearchState) : Mode → Option (List Nat)
  | .standard mode => ProgressionCutReplay.choices candidateKeep parentKeep fuel K H D s mode
  | .budget cut =>
    let cap := nextCap K H D s
    let raw := candidatesWith candidateKeep s.opens s.budget (nextLo K H s) cap
    if BudgetProgression.upper (FilteredFirstEdge.price parentKeep fuel) s.opens s.budget cap cut raw *
        marginWeight K D s < margin K H D s * suffixScale
    then some (raw.filter (fun q ↦ q < cut))
    else none

def withLayer (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (s : SearchState) (mode : Mode) (accept : List Nat → Bool) : Bool :=
  match mode with
  | .standard mode => ProgressionCutReplay.withLayer candidateKeep parentKeep fuel K H D s mode accept
  | .budget cut =>
    withNat (K * s.den) fun a ↦ withNat (H * s.num) fun x ↦
    withNat (a - x) fun gap ↦ withNat (gap * D - a) fun mg ↦
    if mg = 0 then false else
    withNat (a * (D - 1)) fun wt ↦ withNat (max s.lo (x / gap + 1)) fun lo ↦
    withNat ((2 * (s.opens.length + s.budget) + 4) * wt / mg) fun cap ↦
    withNats (candidatesWith candidateKeep s.opens s.budget lo cap) fun raw ↦
      if BudgetProgression.upper (FilteredFirstEdge.price parentKeep fuel) s.opens s.budget cap cut raw *
          wt < mg * suffixScale
      then withNats (raw.filter (fun q ↦ q < cut)) accept
      else false

private theorem layer_value (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (s : SearchState) (mode : Mode) (accept : List Nat → Bool) :
    withLayer candidateKeep parentKeep fuel K H D s mode accept =
      if margin K H D s = 0 then false else
        ((choices candidateKeep parentKeep fuel K H D s mode).map accept).getD false := by
  cases mode with
  | standard mode =>
    cases mode with
    | ordinary cut =>
      by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;> cases cut <;>
        simp only [withLayer, choices, ProgressionCutReplay.withLayer, ProgressionCutReplay.choices,
          GuidedGapReplay.withLayer, GuidedGapReplay.labels, HintedCore.nat_value, HintedCore.list_value,
          nextCap, nextLo, marginWeight, margin, gap, crossA, crossX, hm, if_true, if_false,
          Option.map_some, Option.getD_some]
    | progression cut =>
      by_cases hb : s.budget = 0 <;> by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
        simp [withLayer, choices, ProgressionCutReplay.withLayer, ProgressionCutReplay.choices,
          HintedCore.nat_value, HintedCore.list_value, nextCap, nextLo, marginWeight, margin, gap,
          crossA, crossX, hb, hm]
      split <;> simp_all
      intro too_small
      omega
  | budget cut =>
    by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
      simp only [withLayer, choices, HintedCore.nat_value, HintedCore.list_value, nextCap, nextLo,
        marginWeight, margin, gap, crossA, crossX, hm, if_true, if_false]
    split <;> simp [*]

def checkChildren (check : Nat → Guide → Bool) : List Nat → List Guide → Bool
  | [], [] => true
  | q :: qs, guide :: rest => check q guide && checkChildren check qs rest
  | _, _ => false

def replay (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat)
    (roots : List SearchState) (depth : Nat) : SearchState → Guide → Bool :=
  Nat.rec (motive := fun _ ↦ SearchState → Guide → Bool)
    (fun s guide ↦ match guide with
      | .boundary => PaletteTiles.known roots s
      | .node _ _ => false)
    (fun _ recur s guide ↦ match guide with
      | .boundary => PaletteTiles.known roots s
      | .node mode children => withState s fun state ↦
        withLayer candidateKeep parentKeep fuel K H D state mode fun qs ↦
          checkChildren (fun q next ↦ recur (push state q) next) qs children) depth

inductive Closed (bounds : List SearchState) (candidateKeep parentKeep : Nat → Bool)
    (fuel K H D : Nat) : SearchState → Prop where
  | known (s : SearchState) (member : s ∈ bounds) : Closed bounds candidateKeep parentKeep fuel K H D s
  | node (s : SearchState) (mode : Mode) (qs : List Nat) (positive : margin K H D s ≠ 0)
      (selected : choices candidateKeep parentKeep fuel K H D s mode = some qs)
      (children : ∀ q ∈ qs, Closed bounds candidateKeep parentKeep fuel K H D (push s q)) :
      Closed bounds candidateKeep parentKeep fuel K H D s

private theorem known_mem {roots : List SearchState} {s : SearchState}
    (found : PaletteTiles.known roots s = true) : s ∈ roots := by
  obtain ⟨root, member, eq⟩ := List.any_eq_true.mp found
  have same : s = root := of_decide_eq_true (Bool.and_eq_true_iff.mp eq).2
  simpa only [same] using member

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
    {fuel K H D : Nat}
    (done : ∀ t ∈ roots, Closed bounds candidateKeep parentKeep fuel K H D t)
    (depth : Nat) (s : SearchState) (guide : Guide)
    (checked : replay candidateKeep parentKeep fuel K H D roots depth s guide = true) :
    Closed bounds candidateKeep parentKeep fuel K H D s := by
  induction depth generalizing s guide with
  | zero =>
    cases guide with
    | boundary => exact done s (known_mem checked)
    | node => cases checked
  | succ depth ih =>
    cases guide with
    | boundary => exact done s (known_mem checked)
    | node mode children =>
      change withState s (fun state ↦ withLayer candidateKeep parentKeep fuel K H D state mode
        (fun qs ↦ checkChildren (fun q next ↦
          replay candidateKeep parentKeep fuel K H D roots depth (push state q) next)
          qs children)) = true at checked
      rw [HintedCore.state_value, layer_value] at checked
      split at checked
      next => contradiction
      next positive =>
        cases selected : choices candidateKeep parentKeep fuel K H D s mode with
        | none => simp [selected] at checked
        | some qs =>
          simp only [selected, Option.map_some, Option.getD_some] at checked
          apply Closed.node s mode qs positive selected
          intro q member
          obtain ⟨next, verified⟩ := checked_child checked member
          exact ih (push s q) next verified

end BudgetProgressionReplay

#print axioms BudgetProgressionReplay.closeTile

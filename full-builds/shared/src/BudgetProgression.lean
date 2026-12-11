import ProgressionCutReplay

/-! Вычисление отдельной цены для отмеченных кандидатов и общего резерва. -/
namespace BudgetProgression

open PaletteClosed
open Erdos1052Fast (sortNums)

def isMarked (q : Nat) : Bool := (q + 1) % 3 == 0

def markedBase (cap label : Nat) : Nat :=
  TipProgression.price TipProgression.smallFactors 8 cap (6 * label)

structure Charges where
  cold : Nat → Nat
  hot : Nat → Nat
  free : List Nat
  reserve : Nat

def charges (price : Nat → Nat) (labels : List Nat) (budget cap cut : Nat) (raw : List Nat) : Charges :=
  let rows := ProgressionPruning.priceTable price cut raw
  let ordinary := rows.filter (fun row ↦ !isMarked row.1)
  let marked := rows.filter (fun row ↦ isMarked row.1)
  let cold := fun c ↦ FilteredGapNumbers.slotCap labels c (ProgressionCutReplay.base cap c) ordinary
  let hot := fun c ↦ FilteredGapNumbers.slotCap labels c (markedBase cap c) marked
  let free := (raw.filter (fun q ↦ cut ≤ q)).filter (chargedMark labels)
  let deltas := sortNums true ((labels.map (fun c ↦ hot c - cold c)) ++ free.map price)
  ⟨cold, hot, free, max (markedBase cap 1) (deltas[budget - 1]?.getD 0)⟩

def slot (table : Charges) (c : Nat) : Nat :=
  table.cold c + (table.hot c - table.cold c - table.reserve)

def extra (price : Nat → Nat) (table : Charges) (q : Nat) : Nat := price q - table.reserve

def upper (price : Nat → Nat) (labels : List Nat) (budget cap cut : Nat) (raw : List Nat) : Nat :=
  let table := charges price labels budget cap cut raw
  (labels.map (slot table)).sum + budget * table.reserve + (table.free.map (extra price table)).sum + suffixMer cut

def closes (candidateKeep parentKeep : Nat → Bool) (fuel K H D : Nat) (s : SearchState) : Bool :=
  withState s fun state ↦
    withNat (K * state.den) fun a ↦ withNat (H * state.num) fun x ↦
    withNat (a - x) fun gap ↦ withNat (gap * D - a) fun mg ↦
    if mg = 0 then false else
    withNat (a * (D - 1)) fun wt ↦ withNat (max state.lo (x / gap + 1)) fun lo ↦
    withNat ((2 * (state.opens.length + state.budget) + 4) * wt / mg) fun cap ↦
    withNats (candidatesWith candidateKeep state.opens state.budget lo cap) fun raw ↦
      decide (upper (FilteredFirstEdge.price parentKeep fuel) state.opens state.budget cap lo raw * wt <
        mg * suffixScale)

theorem conditions {candidateKeep parentKeep : Nat → Bool} {fuel K H D : Nat}
    {s : SearchState} (ok : closes candidateKeep parentKeep fuel K H D s = true) :
    0 < margin K H D s ∧
      upper (FilteredFirstEdge.price parentKeep fuel) s.opens s.budget (nextCap K H D s) (nextLo K H s)
        (candidatesWith candidateKeep s.opens s.budget (nextLo K H s) (nextCap K H D s)) *
        marginWeight K D s < margin K H D s * suffixScale := by
  have formula : closes candidateKeep parentKeep fuel K H D s =
      if margin K H D s = 0 then false else
        decide (upper (FilteredFirstEdge.price parentKeep fuel) s.opens s.budget (nextCap K H D s) (nextLo K H s)
          (candidatesWith candidateKeep s.opens s.budget (nextLo K H s) (nextCap K H D s)) *
          marginWeight K D s < margin K H D s * suffixScale) := by
    by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
      simp only [closes, HintedCore.state_value, HintedCore.nat_value, HintedCore.list_value,
        nextCap, nextLo, marginWeight, margin, gap, crossA, crossX, hm, if_true, if_false]
    apply Bool.eq_iff_iff.2
    simp
    exact ⟨decide_eq_true, of_decide_eq_true⟩
  rw [formula] at ok
  split at ok
  next => cases ok
  next margin => exact ⟨Nat.pos_of_ne_zero margin, of_decide_eq_true ok⟩

end BudgetProgression

#print axioms BudgetProgression.conditions

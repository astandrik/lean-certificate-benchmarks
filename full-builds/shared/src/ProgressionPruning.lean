import TipProgression
import HintedCore

/-! Числовая проверка для отсечения состояния с нулевым троичным бюджетом. -/
namespace ProgressionPruning

open PaletteClosed

def base (cap label : Nat) : Nat :=
  TipProgression.price TipProgression.smallFactors 8 cap (2 * label)

def priceTable (price : Nat → Nat) (low : Nat) (candidates : List Nat) : List (Nat × Nat) :=
  (candidates.filter (fun q ↦ low ≤ q)).map (fun q ↦ (q, price q))

def upper (price : Nat → Nat) (labels : List Nat) (cap low : Nat) (candidates : List Nat) : Nat :=
  let rows := priceTable price low candidates
  (labels.map (fun c ↦ FilteredGapNumbers.slotCap labels c (base cap c) rows)).sum + suffixMer low

def closes (candidateKeep parentKeep : Nat → Bool) (parentFuel K H D : Nat) (s : SearchState) : Bool :=
  withState s fun state ↦
    if state.budget = 0 then
      withNat (K * state.den) fun a ↦ withNat (H * state.num) fun x ↦
      withNat (a - x) fun gap ↦ withNat (gap * D - a) fun mg ↦
      if mg = 0 then false else
      withNat (a * (D - 1)) fun wt ↦ withNat (max state.lo (x / gap + 1)) fun lo ↦
      withNat ((2 * (state.opens.length + state.budget) + 4) * wt / mg) fun cap ↦
      withNats (candidatesWith candidateKeep state.opens state.budget lo cap) fun xs ↦
        decide (upper (FilteredFirstEdge.price parentKeep parentFuel) state.opens cap lo xs * wt <
          mg * suffixScale)
    else false

theorem conditions {candidateKeep parentKeep : Nat → Bool} {parentFuel K H D : Nat}
    {s : SearchState} (ok : closes candidateKeep parentKeep parentFuel K H D s = true) :
    s.budget = 0 ∧ 0 < margin K H D s ∧
      upper (FilteredFirstEdge.price parentKeep parentFuel) s.opens (nextCap K H D s) (nextLo K H s)
        (candidatesWith candidateKeep s.opens s.budget (nextLo K H s) (nextCap K H D s)) *
        marginWeight K D s < margin K H D s * suffixScale := by
  have formula : closes candidateKeep parentKeep parentFuel K H D s =
      if s.budget = 0 then
        if margin K H D s = 0 then false else
          decide (upper (FilteredFirstEdge.price parentKeep parentFuel) s.opens (nextCap K H D s) (nextLo K H s)
            (candidatesWith candidateKeep s.opens s.budget (nextLo K H s) (nextCap K H D s)) *
            marginWeight K D s < margin K H D s * suffixScale)
      else false := by
    by_cases hb : s.budget = 0 <;> by_cases hm : (K * s.den - H * s.num) * D - K * s.den = 0 <;>
      simp only [closes, HintedCore.state_value, HintedCore.nat_value, HintedCore.list_value,
        nextCap, nextLo, marginWeight, margin, gap, crossA, crossX, hb, hm, if_true, if_false]
  rw [formula] at ok
  split at ok
  next budget =>
    split at ok
    next => cases ok
    next margin => exact ⟨budget, Nat.pos_of_ne_zero margin, of_decide_eq_true ok⟩
  next => cases ok

end ProgressionPruning

#print axioms ProgressionPruning.conditions

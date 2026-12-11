import BudgetProgressionReplay
import BudgetProgressionSound
import ProgressionCutReplaySound

/-! Принятый сертификат при любом бюджете сохраняет истинный минимум. -/
namespace BudgetProgressionReplay

open Finset Erdos1052Fast

theorem next {U X : Finset ℕ} {K H D : ℕ} {s : PaletteClosed.SearchState}
    {candidateKeep parentKeep : ℕ → Bool} (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep)
    (safeParent : PaletteGeneric.PrimeFilter parentKeep) (fuel : ℕ)
    (C : Problem U K H D) (rep : Represents U X (PaletteOnlyBridge.view s))
    (positive : 0 < PaletteClosed.margin K H D s) {mode : Mode} {qs : List ℕ}
    (selected : choices candidateKeep parentKeep fuel K H D s mode = some qs) :
    ∃ y ∈ U \ X, (∀ q ∈ U \ X, y ≤ q) ∧ y ∈ qs := by
  cases mode with
  | standard mode => exact ProgressionCutReplay.next safeCandidate safeParent fuel C rep positive selected
  | budget cut =>
    let cap := PaletteClosed.nextCap K H D s
    let raw := PaletteClosed.candidatesWith candidateKeep s.opens s.budget (PaletteClosed.nextLo K H s) cap
    change (if BudgetProgression.upper (FilteredFirstEdge.price parentKeep fuel) s.opens s.budget
        cap cut raw * PaletteClosed.marginWeight K D s < PaletteClosed.margin K H D s * PaletteClosed.suffixScale
      then some (raw.filter (fun q ↦ q < cut)) else none) = some qs at selected
    split at selected
    next accepted =>
      obtain rfl := Option.some.inj selected
      obtain ⟨q, hq, least_q, below⟩ := BudgetProgression.next_before (cut := cut)
        safeCandidate safeParent fuel C rep positive accepted
      have ordinary : ProgressionCutReplay.choices candidateKeep parentKeep fuel K H D s
          (.ordinary none) = some raw := by
        simp only [ProgressionCutReplay.choices, GuidedGapReplay.labels, raw, cap]
      obtain ⟨r, hr, least_r, in_raw⟩ := ProgressionCutReplay.next safeCandidate safeParent fuel C rep positive ordinary
      have same : r = q := le_antisymm (least_r q hq) (least_q r hr)
      subst r
      exact ⟨q, hq, least_q, List.mem_filter.mpr ⟨in_raw, decide_eq_true below⟩⟩
    next => cases selected

theorem impossible {U : Finset ℕ} {bounds : List PaletteClosed.SearchState}
    {s : PaletteClosed.SearchState} {candidateKeep parentKeep : ℕ → Bool} {fuel : ℕ}
    (C : Problem U 6561 4096 PaletteTiles.D)
    (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep) (safeParent : PaletteGeneric.PrimeFilter parentKeep)
    (known : K4Compatible.AllInvalid bounds)
    (done : Closed bounds candidateKeep parentKeep fuel 6561 4096 PaletteTiles.D s) :
    Impossible U (PaletteOnlyBridge.view s) := by
  induction done with
  | known state member => exact known state member C
  | node state mode qs positive selected _ ih =>
    intro X rep
    obtain ⟨q, member, least, child⟩ := next safeCandidate safeParent fuel C rep (Nat.pos_of_ne_zero positive) selected
    exact ih q child (insert q X) (push_represents C.forest rep member least)

end BudgetProgressionReplay

#print axioms BudgetProgressionReplay.next
#print axioms BudgetProgressionReplay.impossible

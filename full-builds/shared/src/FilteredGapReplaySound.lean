import FilteredGapReplay
import FilteredGapSound
import K4Compatible

/-! Интерпретация проверенного дерева как невозможности представленного состояния. -/
namespace FilteredGapReplay

open Finset Erdos1052Fast

theorem impossible {U : Finset ℕ} {bounds : List PaletteClosed.SearchState}
    {s : PaletteClosed.SearchState} {candidateKeep parentKeep : ℕ → Bool} {parentFuel : ℕ}
    (C : Problem U 6561 4096 PaletteTiles.D)
    (safeCandidate : PaletteGeneric.PrimeFilter candidateKeep) (safeParent : PaletteGeneric.PrimeFilter parentKeep)
    (known : K4Compatible.AllInvalid bounds)
    (done : Closed bounds candidateKeep parentKeep parentFuel 6561 4096 PaletteTiles.D s) :
    Impossible U (PaletteOnlyBridge.view s) := by
  induction done with
  | boundary state member => exact known state member C
  | node state positive _ ih =>
    intro X rep
    obtain ⟨q, hq, least, child⟩ :=
      FilteredGapSound.step safeCandidate safeParent parentFuel C rep (Nat.pos_of_ne_zero positive)
    exact ih q child (insert q X) (push_represents C.forest rep hq least)

end FilteredGapReplay

#print axioms FilteredGapReplay.impossible

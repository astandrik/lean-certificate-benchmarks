import ResidualPaletteReplay
import K4PrefixStates

/-! Старые безусловные `Closed` и последующие доказанные математические отсечения имеют
общий выход `Invalid`. Проверенная численная запись сама по себе не даёт такого результата. -/
namespace K4Compatible
open Erdos1052Fast PaletteClosed PaletteTiles PaletteOnlyBridge

def Invalid (s : PaletteClosed.SearchState) : Prop :=
  ∀ {U : Finset ℕ}, Problem U 6561 4096 PaletteTiles.D → Impossible U (view s)

theorem of_closed {s : PaletteClosed.SearchState} (h : Closed s) : Invalid s :=
  fun {_} C => impossible_of_closed C h

def AllInvalid (cuts : List PaletteClosed.SearchState) : Prop := ∀ s ∈ cuts, Invalid s

theorem link {cuts : List PaletteClosed.SearchState} (boundaries : AllInvalid cuts) (fuel : ℕ)
    (s : PaletteClosed.SearchState) (checked : replay4 (known cuts) fuel s = true) : Invalid s := by
  intro U C
  refine impossible_of_checked C (skip := known cuts) ?_ fuel s checked
  intro t h
  obtain ⟨q,hq,he⟩ := List.any_eq_true.mp h
  have eq : t=q := of_decide_eq_true (Bool.and_eq_true_iff.mp he).2
  exact boundaries t (by simpa only [eq] using hq) C

end K4Compatible
#print axioms K4Compatible.of_closed
#print axioms K4Compatible.link

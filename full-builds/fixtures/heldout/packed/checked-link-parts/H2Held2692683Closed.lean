import H2Held2692683CertifiedPart0000
import K4PrefixStates

namespace H2Held2692683
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 175000000
theorem checkedRoot : Partition.Done ([383, 751, 2683].foldl PaletteClosed.push (K4PrefixStates.rootAt 269)) := by
  have root_eq : ([383, 751, 2683].foldl PaletteClosed.push (K4PrefixStates.rootAt 269)) = (⟨[2683,751,383,127,37,23],1,393424501871738880,245628051898248335,2684⟩ : PaletteClosed.SearchState) := by decide +kernel
  rw [root_eq]
  exact Partition.c1
end H2Held2692683
#print axioms H2Held2692683.checkedRoot

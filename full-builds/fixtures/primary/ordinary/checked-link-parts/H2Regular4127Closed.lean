import H2Regular4127CertifiedPart0000
import K4PrefixStates

namespace H2Regular4127
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 175000000
theorem checkedRoot : Partition.Done ([151, 1951, 4127].foldl PaletteClosed.push (K4PrefixStates.rootAt 285)) := by
  have root_eq : ([151, 1951, 4127].foldl PaletteClosed.push (K4PrefixStates.rootAt 285)) = (⟨[4127,1951,151,127,47,23],1,455544160062013440,284591866373337545,4128⟩ : PaletteClosed.SearchState) := by decide +kernel
  rw [root_eq]
  exact Partition.c1
end H2Regular4127
#print axioms H2Regular4127.checkedRoot

import BudgetProgressionReplay
import LargeResidualFermatData

namespace H2Regular4127.Partition
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 175000000
abbrev Done := BudgetProgressionReplay.Closed [] LargeResidualFermat.keep PaletteClosed.keep 32 6561 4096 PaletteTiles.D
theorem empty : ∀ s ∈ ([] : List PaletteClosed.SearchState), Done s := by
  intro s hs
  cases hs
theorem more {s : PaletteClosed.SearchState} {roots : List PaletteClosed.SearchState}
    (head : Done s) (tail : ∀ t ∈ roots, Done t) : ∀ t ∈ s :: roots, Done t := by
  intro t member
  rcases List.mem_cons.mp member with rfl | rest
  · exact head
  · exact tail t rest
end H2Regular4127.Partition
#print axioms H2Regular4127.Partition.more

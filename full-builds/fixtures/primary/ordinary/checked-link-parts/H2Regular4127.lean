import H2Regular4127Closed
import BudgetProgressionReplaySound
import LargeResidualFermatSound
import H2OriginalOfInvalid

namespace H2Regular4127
theorem invalid : K4Compatible.Invalid ([151, 1951, 4127].foldl PaletteClosed.push (K4PrefixStates.rootAt 285)) := by
  intro U C
  exact BudgetProgressionReplay.impossible C LargeResidualFermat.safe PaletteOnlyBridge.keep_primes
    (by intro s h; cases h) checkedRoot

theorem original : H2OriginalLocal.Exclusion 4127 {5,11,19,23,31,43,47,61,127,151,1951,4127} :=
  H2OriginalOfInvalid.exclude (s := ([151, 1951, 4127].foldl PaletteClosed.push (K4PrefixStates.rootAt 285))) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) invalid
end H2Regular4127
#print axioms H2Regular4127.invalid
#print axioms H2Regular4127.original

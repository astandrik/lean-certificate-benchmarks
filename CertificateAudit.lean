import H2Regular4127CertifiedPart0000

/-- The 68 tiles close this exact numerical search state in both layouts. -/
theorem checkedNumericalRoot :
    BudgetProgressionReplay.Closed [] LargeResidualFermat.keep PaletteClosed.keep 32 6561 4096
      PaletteTiles.D
      (⟨[4127, 1951, 151, 127, 47, 23], 1, 455544160062013440, 284591866373337545, 4128⟩ :
        PaletteClosed.SearchState) :=
  H2Regular4127.Partition.c1

#print axioms checkedNumericalRoot

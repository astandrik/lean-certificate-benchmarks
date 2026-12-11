import LargeResidualFermatChecks
import FermatPaletteSound
import K4Profile145B751Sound
namespace LargeResidualFermat
theorem safe : PaletteGeneric.PrimeFilter keep := by
  intro q prime allowed
  rw [keep, Case145B751.safe prime allowed, FermatPalette.absent verified prime]
  rfl
end LargeResidualFermat
#print axioms LargeResidualFermat.safe

import K4Profile145B751Verified
import FermatPaletteSound
import K4PrefixStates

/-! Фильтр ветви 145 → 383 → 751. -/
namespace Case145B751
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 250000000

theorem safe : PaletteGeneric.PrimeFilter keep := FermatPalette.safe verified
theorem entry_eq : PaletteClosed.push (PaletteClosed.push (K4PrefixStates.rootAt 145) 383) 751 = entry := by decide +kernel

end Case145B751

#print axioms Case145B751.safe
#print axioms Case145B751.entry_eq

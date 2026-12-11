import K4Profile145B751Tree

/-! Фильтр ветви 145 → 383 → 751. -/
namespace Case145B751
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 250000000

theorem vt000 : FermatPalette.Verified t000 := FermatPalette.verified (by decide +kernel)
theorem vt001 : FermatPalette.Verified t001 := FermatPalette.verified (by decide +kernel)
theorem vt003 : FermatPalette.Verified t003 := FermatPalette.verified (by decide +kernel)
theorem vt004 : FermatPalette.Verified t004 := FermatPalette.verified (by decide +kernel)
theorem vt007 : FermatPalette.Verified t007 := FermatPalette.verified (by decide +kernel)
theorem vt008 : FermatPalette.Verified t008 := FermatPalette.verified (by decide +kernel)
theorem vt010 : FermatPalette.Verified t010 := FermatPalette.verified (by decide +kernel)
theorem vt011 : FermatPalette.Verified t011 := FermatPalette.verified (by decide +kernel)

end Case145B751

#print axioms Case145B751.vt000
#print axioms Case145B751.vt001
#print axioms Case145B751.vt003
#print axioms Case145B751.vt004
#print axioms Case145B751.vt007
#print axioms Case145B751.vt008
#print axioms Case145B751.vt010
#print axioms Case145B751.vt011

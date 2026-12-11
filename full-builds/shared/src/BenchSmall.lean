import PaletteNumeric

/-! Две конечные ветви k=4 с реальными префиксами, стартовые состояния даны литералами. -/

open PaletteClosed
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 160000000

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem subtree45 : replay4 (fun _ ↦ false) 12 ⟨[23,19],4,576,437,24⟩ = true := by decide +kernel
#eval IO.monoMsNow
#print axioms subtree45
set_option profiler true in
set_option profiler.threshold 1 in
theorem subtree246 : replay4 (fun _ ↦ false) 18 ⟨[23,11,5],3,1728,1265,24⟩ = true := by decide +kernel
#eval IO.monoMsNow
#print axioms subtree246

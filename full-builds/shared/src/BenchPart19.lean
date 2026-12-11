import BenchKeys

/-! Все части выбранного числового поддерева. -/

namespace BenchTree
open PaletteTiles PaletteClosed

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 500000000

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t41 : replay4 (known f41) 8 s41 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t6 : replay4 (known f6) 7 s6 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t5 : replay4 (known f5) 9 s5 = true := by decide +kernel
#eval IO.monoMsNow

end BenchTree

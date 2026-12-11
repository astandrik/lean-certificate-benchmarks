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
theorem t149 : replay4 (known f149) 10 s149 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t90 : replay4 (known f90) 16 s90 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t62 : replay4 (known f62) 10 s62 = true := by decide +kernel
#eval IO.monoMsNow

end BenchTree

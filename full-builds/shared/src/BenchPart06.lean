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
theorem t1472 : replay4 (known f1472) 8 s1472 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t1433 : replay4 (known f1433) 8 s1433 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t1376 : replay4 (known f1376) 8 s1376 = true := by decide +kernel
#eval IO.monoMsNow

end BenchTree

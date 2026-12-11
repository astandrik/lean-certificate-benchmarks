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
theorem t1231 : replay4 (known f1231) 8 s1231 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t1197 : replay4 (known f1197) 9 s1197 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t1131 : replay4 (known f1131) 10 s1131 = true := by decide +kernel
#eval IO.monoMsNow

end BenchTree

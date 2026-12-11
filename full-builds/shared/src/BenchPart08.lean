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
theorem t1335 : replay4 (known f1335) 8 s1335 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t1305 : replay4 (known f1305) 10 s1305 = true := by decide +kernel
#eval IO.monoMsNow

#eval IO.monoMsNow
set_option profiler true in
set_option profiler.threshold 1 in
theorem t1264 : replay4 (known f1264) 8 s1264 = true := by decide +kernel
#eval IO.monoMsNow

end BenchTree

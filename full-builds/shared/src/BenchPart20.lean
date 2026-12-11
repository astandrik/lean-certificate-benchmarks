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
theorem t1 : replay4 (known f1) 12 s1 = true := by decide +kernel
#eval IO.monoMsNow

end BenchTree

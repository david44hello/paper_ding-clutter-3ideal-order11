/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Ding.TableData
import Mathlib.Tactic.FinCases
@[expose] public section

namespace Ding.Table2

-- Each decision reduces 64 masks. The exhaustive case split transports the
-- closed certificates to any block index without a 2048-mask decision.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem blocks_correct (k : Kind) (j : Fin 32) : BlockCorrect k j := by
  cases k <;> fin_cases j <;> decide +kernel

end Ding.Table2

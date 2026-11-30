import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 0: covers `i ∈ [0, 109)` (109 bins, 177,234 MACs). -/
theorem slice_0_ok : AutocorrRulers.CertData.checkSlice 0 109 = true := by decide

end AutocorrRulers.Check

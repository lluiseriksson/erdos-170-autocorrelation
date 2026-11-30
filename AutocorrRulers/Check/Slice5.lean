import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 5: covers `i ∈ [652, 841)` (189 bins, 176,526 MACs). -/
theorem slice_5_ok : AutocorrRulers.CertData.checkSlice 652 841 = true := by decide

end AutocorrRulers.Check

import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 7: covers `i ∈ [1087, 1680)` (593 bins, 176,121 MACs). -/
theorem slice_7_ok : AutocorrRulers.CertData.checkSlice 1087 1680 = true := by decide

end AutocorrRulers.Check

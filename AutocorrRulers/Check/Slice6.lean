import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 6: covers `i ∈ [841, 1087)` (246 bins, 176,259 MACs). -/
theorem slice_6_ok : AutocorrRulers.CertData.checkSlice 841 1087 = true := by decide

end AutocorrRulers.Check

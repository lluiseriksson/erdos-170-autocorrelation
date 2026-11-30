import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 2: covers `i ∈ [226, 352)` (126 bins, 175,329 MACs). -/
theorem slice_2_ok : AutocorrRulers.CertData.checkSlice 226 352 = true := by decide

end AutocorrRulers.Check

import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 1: covers `i ∈ [109, 226)` (117 bins, 177,021 MACs). -/
theorem slice_1_ok : AutocorrRulers.CertData.checkSlice 109 226 = true := by decide

end AutocorrRulers.Check

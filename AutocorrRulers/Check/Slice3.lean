import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 3: covers `i ∈ [352, 493)` (141 bins, 177,378 MACs). -/
theorem slice_3_ok : AutocorrRulers.CertData.checkSlice 352 493 = true := by decide

end AutocorrRulers.Check

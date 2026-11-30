import AutocorrRulers.CertData

namespace AutocorrRulers.Check

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- Kernel-verified slice 4: covers `i ∈ [493, 652)` (159 bins, 176,172 MACs). -/
theorem slice_4_ok : AutocorrRulers.CertData.checkSlice 493 652 = true := by decide

end AutocorrRulers.Check

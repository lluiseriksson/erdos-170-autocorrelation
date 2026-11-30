import AutocorrRulers.Check.Slice0
import AutocorrRulers.Check.Slice1
import AutocorrRulers.Check.Slice2
import AutocorrRulers.Check.Slice3
import AutocorrRulers.Check.Slice4
import AutocorrRulers.Check.Slice5
import AutocorrRulers.Check.Slice6
import AutocorrRulers.Check.Slice7

namespace AutocorrRulers.Check

/-- All 8 kernel-verified slices covering `[0, 1680)` (plus `tail_ok` covering `[1680, 2000)`). -/
def sliceBounds : List (Nat × Nat) := [(0, 109), (109, 226), (226, 352), (352, 493), (493, 652), (652, 841), (841, 1087), (1087, 1680)]

end AutocorrRulers.Check

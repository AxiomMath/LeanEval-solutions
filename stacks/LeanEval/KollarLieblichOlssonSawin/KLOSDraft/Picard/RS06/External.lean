module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.RS06.Defs

set_option maxSynthPendingDepth 3

/-!
# RS06 (compatibility shim)

The external inputs (now proved) of the abandoned Ravindra–Srinivas route (`ext_hironaka`,
`ext_zero_npvar`, `ext_bertini_zt`) were deleted as off the critical path.  This file only
re-exports `RS06.Defs`, for importers (`Arithmetic/Descent/Lnt/Model.lean`).
-/

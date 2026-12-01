
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.CentralGm
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.CentralDescent
import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.CentralEven

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The central fibre of the conical local model

Umbrella file, split into `CentralGm` (Kummer / `𝔾_m` cohomology), `CentralDescent`
(odd case, projectivisation, Frobenius datum) and `CentralEven` (even case, `hc_central`).
-/

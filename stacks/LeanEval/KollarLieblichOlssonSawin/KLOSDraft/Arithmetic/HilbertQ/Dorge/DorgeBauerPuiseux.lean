/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauerPuiseux.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerPuiseuxDensity

set_option maxSynthPendingDepth 3

/-!
# Dörge–Bauer density estimate (assembled after the Puiseux tail bound)

Thin re-export of the pieces `DorgeBauerPuiseuxData`, `DorgeBauerPuiseuxBranches`,
`DorgeBauerPuiseuxLocus` and `DorgeBauerPuiseuxDensity` (the former single file was split
for compile-time reasons). -/

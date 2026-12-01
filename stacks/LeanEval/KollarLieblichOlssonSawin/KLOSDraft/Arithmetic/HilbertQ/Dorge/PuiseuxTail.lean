/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/PuiseuxTail.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module


public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.Growth
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.RamifiedSection
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.Laurent
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.PuiseuxTail.TailBound

set_option maxSynthPendingDepth 3

/-!
# Puiseux tail bounds for complex algebraic branches at infinity

Thin re-export of the parts `PuiseuxTail.Growth`, `PuiseuxTail.RamifiedSection`,
`PuiseuxTail.Laurent` and `PuiseuxTail.TailBound`.
-/

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauerBranches.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/


module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerBranches.Growth

set_option maxSynthPendingDepth 3

/-!
# Real algebraic branches for the Dörge–Bauer argument

Thin re-export of the parts `DorgeBauerBranches.Reflection`, `.RealBranches`, `.Growth`.
-/

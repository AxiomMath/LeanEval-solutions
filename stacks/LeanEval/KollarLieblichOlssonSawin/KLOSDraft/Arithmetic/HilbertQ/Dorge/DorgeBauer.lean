/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/- Ported from https://github.com/Timeroot/InverseGaloisProblem (commit 973f72c1900fb72c460833448b472899fa659366), file InverseGalois/Hilbert/Analytic/DorgeBauer.lean, Apache-2.0 (as stated in the file headers); adapted to the Lean module system and namespace `KLOS.HilbertQ`. -/

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.IntegralModelExists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.ResolventConstruction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.SmoothRootBranches
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.SmoothSeparableReduction
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.IntegerPointsSublinear
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerAlgebra
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerRootLocus
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.DorgeBauerSmoothArcs

set_option maxSynthPendingDepth 3

/-!
# Dörge–Bauer Infrastructure for Hilbert's Irreducibility Theorem

Umbrella module, split into `DorgeBauerAlgebra` (Gauss lemma, root bounds, finite bad
specializations), `DorgeBauerRootLocus` (integer-root locus) and `DorgeBauerSmoothArcs`
(Bombieri–Pila core for smooth arcs). The counterexamples to the dropped abstract statement
live in `GraphIntegerPointsCounterexample`, which is not imported here.
-/

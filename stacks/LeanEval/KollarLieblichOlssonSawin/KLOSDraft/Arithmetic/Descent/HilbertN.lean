module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNCore
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNOne
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertRestrictFrac

set_option maxSynthPendingDepth 3

/-!
# Several-variable Hilbert sets: umbrella file (see `blueprint/B-descent-HilbertN.md`)

* `HilbertNCore`: `IsHilbertSetN`, closure properties, density (`IsHilbertSetN.exists_eval_ne_zero`),
  `IsHilbertSet.infinite`.
* `HilbertNOne`: `isHilbertSet_iff_isHilbertSetN_one`.
* `HilbertRestrictFrac`: `IsHilbertSet.restrict_fracN` (Hilbert sets of `k(x₁..x_n)` restricted to `k`).
-/

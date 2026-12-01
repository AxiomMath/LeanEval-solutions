module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Forms
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Variety
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.Reduced

set_option maxSynthPendingDepth 3

/-!
# `X_K` is reduced; `bs_ne_univ`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

/-- **(R)** `X_K` is reduced for every field `K ⊇ k` (`X` reduced, `k` of characteristic `0`, hence
perfect: geometrically reduced). -/
theorem isReduced_XA [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    (K : Type u) [Field K] [Algebra k K] : IsReduced (XA f K) := by
  haveI : CharZero k := hX.charZero
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : IsReduced X := inferInstance
  haveI : GeometricallyReduced f := geometricallyReduced_of_isReduced f
  exact GeometricallyReduced.geometrically_isReduced (f := f) (specOver k K)
    (pullback.fst f (specOver k K)) (pullback.snd f (specOver k K))
    (IsPullback.of_hasPullback f (specOver k K))

end KLOS.Chow.N1.Calc

end

module

public import Mathlib.AlgebraicGeometry.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Open subschemes of noetherian schemes

A small helper for the G3 part of the Lang–Néron descent: open subschemes of noetherian schemes
are noetherian.

## Main results
* `KLOS.Descent.Lnt.G3.isNoetherian_opens` : an open subscheme of a noetherian scheme is
  noetherian.
-/

@[expose] public noncomputable section

open AlgebraicGeometry

universe u

namespace KLOS.Descent.Lnt.G3

/-- An open subscheme of a noetherian scheme is noetherian. -/
theorem isNoetherian_opens {W : Scheme.{u}} [IsNoetherian W] (U : W.Opens) :
    IsNoetherian U.toScheme := by
  haveI : IsLocallyNoetherian U.toScheme := inferInstance
  haveI : TopologicalSpace.NoetherianSpace W := inferInstance
  haveI : TopologicalSpace.NoetherianSpace U := TopologicalSpace.NoetherianSpace.set _
  haveI : CompactSpace U.toScheme := inferInstanceAs (CompactSpace U)
  exact {}

end KLOS.Descent.Lnt.G3

end

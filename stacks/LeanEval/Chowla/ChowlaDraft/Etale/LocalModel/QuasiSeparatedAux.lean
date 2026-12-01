module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# A separated morphism over a quasi-separated base has quasi-separated source

Stated in a file with minimal imports: with the full étale-cohomology import closure the
instance search `IsSeparated f → QuasiSeparated f` times out.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace ChowlaDraft

/-- If `f : X ⟶ Y` is separated and `Y` is a quasi-separated space then so is `X`. -/
theorem quasiSeparatedSpace_of_isSeparated_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiSeparatedSpace Y] [IsSeparated f] : QuasiSeparatedSpace X :=
  haveI : QuasiSeparated f := inferInstance
  AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated f

end ChowlaDraft

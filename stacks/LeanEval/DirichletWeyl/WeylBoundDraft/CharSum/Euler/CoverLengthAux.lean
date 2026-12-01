module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Auxiliary instance lemmas for `CoverLength.lean`

Typeclass search for `IsSeparated f → QuasiSeparated f` times out in the large import closure
of `CoverLength.lean`; we record it here in a small environment.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DirichletWeylBound.CharSum

/-- Separated morphisms are quasi-separated. -/
theorem quasiSeparated_of_isSeparated' {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] :
    QuasiSeparated f := by
  have d1 : IsClosedImmersion (pullback.diagonal f) := IsSeparated.isClosedImmersion_diagonal
  have d2 : IsAffineHom (pullback.diagonal f) := inferInstance
  exact ⟨inferInstance⟩

end DirichletWeylBound.CharSum

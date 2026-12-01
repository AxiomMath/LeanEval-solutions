module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Base change of a morphism of affine schemes

Small instance-search wrappers: the base change `pullback.fst f η` of a morphism `η : T ⟶ S` of
affine schemes is quasi-compact and quasi-separated.  (Kept in a separate file so that instance
search runs in a small environment.)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ChowlaDraft
namespace VanishingCycles

variable {X S T : Scheme.{u}} (f : X ⟶ S) (η : T ⟶ S) [IsAffine T] [IsAffine S]

/-- The base change `X ×_S T ⟶ X` of a morphism of affine schemes is quasi-compact. -/
theorem quasiCompact_pullback_fst_of_isAffine : QuasiCompact (pullback.fst f η) := inferInstance

/-- The base change `X ×_S T ⟶ X` of a morphism of affine schemes is quasi-separated. -/
theorem quasiSeparated_pullback_fst_of_isAffine : QuasiSeparated (pullback.fst f η) :=
  inferInstance

end VanishingCycles
end ChowlaDraft

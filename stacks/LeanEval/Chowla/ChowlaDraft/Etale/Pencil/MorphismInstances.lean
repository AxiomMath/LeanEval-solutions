module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Instance shortcuts for morphisms of schemes

Typeclass inference for `QuasiSeparated` / `QuasiCompact` of a separated / proper morphism diverges once the
`Stacks` libraries are imported, so we record the Mathlib instances as lemmas in a file that only imports
Mathlib.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace ChowlaDraft.Pencil

/-- Separated morphisms are quasi-separated. -/
theorem quasiSeparated_of_isSeparated {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] :
    QuasiSeparated f := inferInstance

/-- Proper morphisms are quasi-compact. -/
theorem quasiCompact_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    QuasiCompact f := inferInstance

/-- Proper morphisms are separated. -/
theorem isSeparated_of_isProper {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f] :
    IsSeparated f := inferInstance

end ChowlaDraft.Pencil

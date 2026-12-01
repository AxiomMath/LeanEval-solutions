module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Module

/-- The orbit of an additive subgroup `A` of `V` under `SL(V)` (linear automorphisms of determinant 1). -/
def slOrbit (F : Type) [Field F] {V : Type} [AddCommGroup V] [Module F V] (A : AddSubgroup V) :
    Set (AddSubgroup V) :=
  {B | ∃ ℓ : V ≃ₗ[F] V, LinearEquiv.det ℓ = 1 ∧ B = A.map ℓ.toLinearMap.toAddMonoidHom}

end CFSG.Applications.LeanEval.FiveTransitive.Patton

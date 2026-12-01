module

public import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModulesConstantRing

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The quadratic Kummer sheaf over an arbitrary ring, with `ZMod N` coefficients

`kummerSheafN N G = coker (Λ ⟶ π_* π⁻¹ Λ)` for the double cover `π : y² = G` of `Spec A`
(`Λ = ZMod N`). For `A = PrincipalOpenRing k n G` and `N = ℓ` this is definitionally
`Kummer.kummerSheaf` (`Hc_eq_HcN`, MainEstimate/Bridge.lean). Moved here from Bridge.lean so that
the pencil family (MainEstimate/Family.lean) can use it.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology

universe u

namespace ChowlaAndTwinPrimeOverFqT

/-! ### Kummer sheaf and `H_c` with `ZMod N` coefficients -/

section KummerN

variable (N : ℕ)

/-- The constant sheaf `ZMod N` on the small étale site of `X`. -/
abbrev constSheafN (X : Scheme.{u}) : EtaleModules.{u, 0} (ZMod N) X :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ZMod N))).obj
    (ModuleCat.of (ZMod N) (ULift.{u + 1} (ZMod N)))

variable {A : Type u} [CommRing A]

/-- The quadratic Kummer sheaf `coker (Λ ⟶ π_* π⁻¹ Λ)` of `y² = G` over `Spec A`, with
`Λ = ZMod N` coefficients. -/
def kummerSheafN (G : A) : EtaleModules.{u, 0} (ZMod N) (Spec (.of A)) :=
  Limits.cokernel ((etaleModuleInverseImageAdj.{u, 0} (ZMod N)
    (ChowlaDraft.QuadraticCover.coverHom G)).unit.app (constSheafN N (Spec (.of A))))

end KummerN

end ChowlaAndTwinPrimeOverFqT

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportGeometricVanishing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyExt

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `H^i_c(X_k̄, F) ≅ Ext^i_{X̄_k̄}(Λ, j_! F_k̄)`

Leaf 2 of the Artin vanishing route (see `ArtinVanishing.lean`).  Compose
`compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup` (base change to `k̄` through the
base-changed compactification) with `compactlySupportedCohomologyGroupSingleIsoExt`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  Stacks.EtaleCohomology

universe u

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] HasDerivedCategory.standard

/-- **`H^i_c(X_k̄, F) ≅ Ext^i_{X̄_k̄}(Λ, j_! F)`** (in abelian groups), `X̄_k̄` the base change of
the
compactification, `F` the pullback of `G` to `X_k̄`.  (Type inferred from the two composed isos.) -/
def compactSupportSheafCohomologyIsoExt (Λ : Type) [CommRing Λ] {k : Type u} [Field k]
    [Fintype k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (j : CompactificationOf (Over.mk f)) (kbar : Type u)
    [Field kbar] [Algebra k kbar] (G : EtaleModules.{u, 0} Λ X) (i : ℕ) :=
  (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).mapIso
      (compactSupportSheafCohomologyIsoCompactlySupportedCohomologyGroup Λ f j kbar G i) ≪≫
    compactlySupportedCohomologyGroupSingleIsoExt Λ kbar
      (pullback.snd f (Stacks.Frobenius.specAlgebraMap k kbar))
      (compactificationFieldBaseChange f j kbar) _ i

end DirichletWeylBound.CharSum.PV

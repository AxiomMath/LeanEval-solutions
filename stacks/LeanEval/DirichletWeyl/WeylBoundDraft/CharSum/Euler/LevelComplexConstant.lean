module




public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Transport of the length Euler characteristic along isomorphisms of complexes
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SmallEtale
open Stacks.Frobenius Stacks.InverseSystem
open CategoryTheory.FilteredDerived Stacks.Trace CategoryTheory.Abelian

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
  [Algebra k kbar]

/-- The compactly supported cohomology groups are isomorphic along an isomorphism of complexes. -/
noncomputable def compactSupportFrobeniusCohomologyGroupIso
    {K K' : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)} (e : K ≅ K') (i : ℤ) :
    compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i ≅
      compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K' i :=
  ((etaleModuleExtensionByZero.{u, 0} Λ j.immersion).mapCochainComplexPlus ⋙
    (etaleModuleInverseImage.{u, 0} Λ (fieldBaseChangeProj (Over.mk j.toBase)
      kbar)).mapCochainComplexPlus ⋙
    DerivedCategory.Plus.Q ⋙
    etaleModuleDerivedDirectImage.{u, 0} Λ
        (pullback.snd (Over.mk j.toBase).hom (specAlgebraMap k kbar)) ⋙
    etaleModuleDerivedGlobalSections.{u, 0} Λ (Spec (.of kbar)) ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{max (u + 1) 0} Λ) i).mapIso e

end DirichletWeylBound.CharSum

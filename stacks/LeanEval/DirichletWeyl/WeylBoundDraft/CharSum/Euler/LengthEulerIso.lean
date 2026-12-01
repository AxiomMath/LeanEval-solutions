module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Euler.LevelTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalCompactSupportFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.IdempotentCoefficientReduction

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Isomorphism invariance of the compactly supported cohomology groups
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DirichletWeylBound.CharSum

open Stacks.EtaleCohomology

variable (Λ : Type) [CommRing Λ] {k : Type u} [Field k] [Fintype k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (kbar : Type u) [Field kbar]
  [Algebra k kbar]

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

/-- `Hⁱ_c` is invariant under isomorphism of complexes. -/
noncomputable def compactSupportGroupIso {K K' : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)}
    (e : K ≅ K') (i : ℤ) :
    compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i ≅
      compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K' i :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).mapIso
    ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).mapIso e)

omit [Fintype k] in
theorem compactSupportGroup_length_eq {K K' : CochainComplex.Plus (EtaleModules.{u, 0} Λ X)}
    (e : K ≅ K') (i : ℤ) :
    Module.length Λ (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i) =
      Module.length Λ (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K' i) :=
  (Iso.toLinearEquiv (compactSupportGroupIso Λ f j kbar e i)).length_eq

omit [Fintype k] in
theorem compactSupportGroup_length_eq_zero_of_isZero {K : CochainComplex.Plus
    (EtaleModules.{u, 0} Λ X)}
    (hK : IsZero K) (i : ℤ) :
    Module.length Λ (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i) = 0 := by
  have := Stacks.EtaleCohomology.compactSupportFrobeniusFunctor_additive.{u, 0} Λ f j kbar
  have h2 := ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u + 1} Λ) i).map_isZero
    ((compactSupportFrobeniusFunctor.{u, 0} Λ f j kbar).map_isZero hK))
  have : Subsingleton (compactSupportFrobeniusCohomologyGroup.{u, 0} Λ f j kbar K i) :=
    (ModuleCat.isZero_iff_subsingleton).1 h2
  exact Module.length_eq_zero

theorem isZero_singlePlusFunctor_obj {C : Type*} [Category* C] [Abelian C] {F : C}
    (hF : IsZero F) : IsZero ((Stacks.DerivedIndexing.singlePlusFunctor _ 0).obj F) := by
  have := Stacks.EtaleCohomology.additive_singlePlusFunctor (C := C) 0
  exact Functor.map_isZero _ hF

end DirichletWeylBound.CharSum

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.ExtVanishing
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.PV.ArtinVanishing.ExtBridge
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.CompactSupportSheafFiniteness
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.PoincareDualityFibrationStepProof
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.BaseChangeUnibranch
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# `H^i_c(X_k̄, G) = 0` for `i < d`, `G` locally constant of `ℤ/ℓ`-modules, `X_k̄` smooth affine
irreducible

Assembly: independence of the compactification, then the Ext bridge
(`compactSupportSheafCohomologyIsoExt`) and
`subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.EtaleCohomology.ExtensionTorsor Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.PV

attribute [local instance] HasDerivedCategory.standard

/-- **`H^i_c(X_k̄, G) = 0` for `i < d`** for `G` a locally constant sheaf of finite type of
`ℤ/ℓ`-modules on `X` affine, smooth of relative dimension `d` over a finite field `k`, with
`X_k̄` irreducible. -/
theorem subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_nat (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosed kbar] (hℓ : IsUnit (ℓ : kbar)) {X : Scheme.{0}} [IsAffine X] [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (d : ℕ) [SmoothOfRelativeDimension d f]
    (G : EtaleModules.{0, 0} (ZMod ℓ) X)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology G)
    (i : ℕ) (hi : i < d) :
    Subsingleton ((compactSupportSheafCohomology (ZMod ℓ) f j kbar i).obj G) := by
  classical
  obtain ⟨j', hj'⟩ := exists_compactification_topologicalKrullDim_le (k := k) d f
  have hm : ℓ • 𝟙 G = 0 := by
    apply Sheaf.hom_ext
    ext V x
    show ℓ • x = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod ℓ), ZMod.natCast_self, zero_smul]
  suffices h : Subsingleton ((compactSupportSheafCohomology (ZMod ℓ) f j' kbar i).obj G) from
    @Equiv.subsingleton _ _ (compactSupportSheafCohomologyCompactificationIso (ZMod ℓ) f kbar j
      j' G ℓ (Fact.out : ℓ.Prime).pos hm i).toLinearEquiv.toEquiv h
  let g := Stacks.Frobenius.specAlgebraMap k kbar
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := d)
  have : SmoothOfRelativeDimension d (pullback.snd f g) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (IsPullback.of_hasPullback f g) ‹_›
  have : IsAffine (pullback f g : Scheme.{0}) := inferInstance
  have : IsLocallyNoetherian (pullback f g : Scheme.{0}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f g)
  have : IsNoetherian (pullback f g : Scheme.{0}) := {}
  have : TopologicalSpace.NoetherianSpace (pullback f g : Scheme.{0}) := inferInstance
  have hdim : topologicalKrullDim (compactificationFieldBaseChange f j' kbar).space ≤ d := by
    have : LocallyOfFiniteType j'.toBase := inferInstance
    exact ((topologicalKrullDim_baseChange k kbar (pullback.fst j'.toBase g)
      (pullback.snd j'.toBase g) j'.toBase (IsPullback.of_hasPullback _ _)).trans_le hj')
  have hext := subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine ℓ kbar hℓ d
    (pullback.snd f g) (compactificationFieldBaseChange f j' kbar) hdim
    ((etaleModuleInverseImage.{0, 0} (ZMod ℓ) (pullback.fst f g)).obj G)
    (isFiniteTypeLocallyConstant_etaleModuleInverseImage _ _ G hG) i hi
  exact @Equiv.subsingleton _ _
    (compactSupportSheafCohomologyIsoExt (ZMod ℓ) f j' kbar G i).addCommGroupIsoToAddEquiv.toEquiv
    hext

/-- `H^i_c(X_k̄, G) = 0` for `i < d` (`i : ℤ`) without any irreducibility hypothesis on `X_k̄`:
`X_k̄` is a finite disjoint union of irreducible components, handled at the Ext level by
`subsingleton_ext_unitSheaf_extensionByZero_of_lt_dim_affine`. -/
theorem subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_general (ℓ : ℕ)
    [Fact ℓ.Prime]
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosed kbar] (hℓ : IsUnit (ℓ : kbar)) {X : Scheme.{0}} [IsAffine X] [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (d : ℕ) [SmoothOfRelativeDimension d f]
    (G : EtaleModules.{0, 0} (ZMod ℓ) X)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology G)
    (i : ℤ) (hi : i < d) :
    Subsingleton ((compactSupportSheafCohomology (ZMod ℓ) f j kbar i).obj G) := by
  rcases lt_or_ge i 0 with h | h
  · have : ((sheafSingleComplex (ZMod ℓ)).obj G).obj.IsStrictlyGE 0 := by
      show CochainComplex.IsStrictlyGE ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj G) 0
      infer_instance
    have := isGE_compactSupportFrobeniusFunctor_obj.{0, 0} (ZMod ℓ) f j kbar
      ((sheafSingleComplex (ZMod ℓ)).obj G) 0
    exact (ModuleCat.isZero_iff_subsingleton.1
      (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i h))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_nat ℓ kbar hℓ f j d G hG
      n (by exact_mod_cast hi)

/-- `H^i_c(X_k̄, G) = 0` for `i < d` (`i : ℤ`; negative degrees vanish for any sheaf in degree
`0`). -/
theorem subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine (ℓ : ℕ) [Fact ℓ.Prime]
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosed kbar] (hℓ : IsUnit (ℓ : kbar)) {X : Scheme.{0}} [IsAffine X] [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (d : ℕ) [SmoothOfRelativeDimension d f]
    [IrreducibleSpace ↥(pullback f (Stacks.Frobenius.specAlgebraMap k kbar))]
    (G : EtaleModules.{0, 0} (ZMod ℓ) X)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod ℓ) X.smallEtaleTopology G)
    (i : ℤ) (hi : i < d) :
    Subsingleton ((compactSupportSheafCohomology (ZMod ℓ) f j kbar i).obj G) := by
  exact subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_general ℓ kbar hℓ f j d G
      hG i hi

/-- Variant of the previous result with coefficients `ℤ/N`, `N = ℓ` (to avoid casts along
`ℓ ^ (0 + 1) = ℓ`). -/
theorem subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_of_eq (ℓ N : ℕ)
    [Fact ℓ.Prime] (hN : N = ℓ)
    {k : Type} [Field k] [Fintype k] (kbar : Type) [Field kbar] [Algebra k kbar]
    [IsAlgClosed kbar] (hℓ : IsUnit (ℓ : kbar)) {X : Scheme.{0}} [IsAffine X] [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (d : ℕ) [SmoothOfRelativeDimension d f]
    (G : EtaleModules.{0, 0} (ZMod N) X)
    (hG : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod N) X.smallEtaleTopology G)
    (i : ℤ) (hi : i < d) :
    Subsingleton ((compactSupportSheafCohomology (ZMod N) f j kbar i).obj G) := by
  subst hN
  exact subsingleton_compactSupportSheafCohomology_zmod_of_lt_dim_affine_general _ kbar hℓ f j d G
    hG i hi

end DirichletWeylBound.CharSum.PV

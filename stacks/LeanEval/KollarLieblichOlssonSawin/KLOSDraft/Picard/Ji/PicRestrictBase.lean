module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.KerGenericFibre
public import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularProjectiveSpace

set_option maxSynthPendingDepth 3

/-!
# Geometry of the total space of `SettingPn` (helpers for `pic_restrict_ker_torsion`)

The `ℙᵐ` analogues of `KLOSDraft/Arithmetic/Neron/Easy/{P1,TGeom,BaseU}.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron

universe u

namespace KLOS.Ji

attribute [local instance] MvPolynomial.gradedAlgebra


variable {k : Type u} [Field k] {U T : Scheme.{u}} {m : ℕ} {j : U ⟶ Pn k m} {π : T ⟶ U}

theorem isIntegral_Pn : IsIntegral (Pn k m) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k m

theorem Pn.toSpec_eq_picRestrict :
    Pn.toSpec k m = Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff k m := by
  unfold Pn.toSpec KLOS.LeanEvalDefs.projToSpec
    Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
  simp [GradedRing.projZeroRingHom']
  symm
  have hm : (MvPolynomial.C r : MvPolynomial (Fin (m + 1)) k) ∈
      MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k 0 := MvPolynomial.isHomogeneous_C _ _
  exact DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) hm

theorem locallyOfFiniteType_Pn_toSpec : LocallyOfFiniteType (Pn.toSpec k m) := by
  have := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k m
  rw [Pn.toSpec_eq_picRestrict]; infer_instance

theorem isLocallyNoetherian_Pn : IsLocallyNoetherian (Pn k m) :=
  Stacks.AlgebraicGeometry.Proj.isLocallyNoetherian_proj _

theorem compactSpace_Pn : CompactSpace (Pn k m) :=
  Stacks.AlgebraicGeometry.ProjPolyChart.compactSpace_proj k m

theorem SettingPn.smooth_toSpec (h : SettingPn k m U T j π) :
    Smooth (π ≫ j ≫ Pn.toSpec k m) := by
  haveI := h.isOpenImmersion
  haveI := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k m
  haveI : Smooth (Pn.toSpec k m) := by rw [Pn.toSpec_eq_picRestrict]; infer_instance
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  infer_instance

theorem SettingPn.isRegular_T (h : SettingPn k m U T j π) : IsRegular T :=
  haveI := h.smooth_toSpec
  isRegular_of_smooth_over_field (π ≫ j ≫ Pn.toSpec k m)

theorem SettingPn.locallyOfFiniteType_toSpec (h : SettingPn k m U T j π) :
    LocallyOfFiniteType (π ≫ j ≫ Pn.toSpec k m) := by
  haveI := h.isOpenImmersion
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI := locallyOfFiniteType_Pn_toSpec (k := k) (m := m)
  haveI : LocallyOfFiniteType (j ≫ Pn.toSpec k m) := inferInstance
  infer_instance

theorem SettingPn.isLocallyNoetherian_T (h : SettingPn k m U T j π) : IsLocallyNoetherian T := by
  haveI := h.locallyOfFiniteType_toSpec
  exact LocallyOfFiniteType.isLocallyNoetherian (π ≫ j ≫ Pn.toSpec k m)

theorem SettingPn.isNormal_T (h : SettingPn k m U T j π) : IsNormal T :=
  isNormal_of_isRegular T h.isRegular_T

theorem SettingPn.isIntegral_U (h : SettingPn k m U T j π) : IsIntegral U := by
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  exact isIntegral_of_isOpenImmersion j

theorem SettingPn.connectedSpace_fibre (h : SettingPn k m U T j π) (y : U) :
    ConnectedSpace (π.base ⁻¹' {y}) := by
  have hc : ConnectedSpace (Scheme.Hom.fiber π y) := h.connected (U.residueField y) _
  exact (Scheme.Hom.fiberHomeo π y).surjective.connectedSpace (Scheme.Hom.fiberHomeo π y).continuous

theorem SettingPn.surjective_base (h : SettingPn k m U T j π) : Function.Surjective π.base := by
  intro y
  obtain ⟨⟨x, hx⟩⟩ := (h.connectedSpace_fibre y).toNonempty
  exact ⟨x, hx⟩

theorem SettingPn.connectedSpace_T (h : SettingPn k m U T j π) : ConnectedSpace T := by
  haveI := h.isIntegral_U
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : PreconnectedSpace U := inferInstance
  haveI : PreconnectedSpace T := preconnectedSpace_of_isOpenMap_of_fibres π.base π.isOpenMap
    h.surjective_base fun y => isPreconnected_iff_preconnectedSpace.mpr (h.connectedSpace_fibre y).toPreconnectedSpace
  exact { toNonempty := ⟨(h.surjective_base (Classical.choice h.nonempty)).choose⟩ }

theorem SettingPn.isIntegral_T (h : SettingPn k m U T j π) : IsIntegral T := by
  haveI := h.isLocallyNoetherian_T
  haveI := h.isNormal_T
  haveI := h.connectedSpace_T
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal

theorem SettingPn.noetherianSpace_U (h : SettingPn k m U T j π) :
    TopologicalSpace.NoetherianSpace U := by
  haveI := h.isOpenImmersion
  haveI := isLocallyNoetherian_Pn (k := k) (m := m)
  haveI := compactSpace_Pn (k := k) (m := m)
  haveI : IsNoetherian (Pn k m) := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace (Pn k m) := IsNoetherian.noetherianSpace
  exact j.isEmbedding.isInducing.noetherianSpace

theorem SettingPn.isLocallyNoetherian_U (h : SettingPn k m U T j π) : IsLocallyNoetherian U := by
  haveI := h.isOpenImmersion
  haveI := locallyOfFiniteType_Pn_toSpec (k := k) (m := m)
  haveI : LocallyOfFiniteType (j ≫ Pn.toSpec k m) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (j ≫ Pn.toSpec k m)

theorem uniqueFactorizationMonoid_stalk_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsOpenImmersion g] (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  haveI : IsIso (g.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap g x
  exact MulEquiv.uniqueFactorizationMonoid
    (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv.toMulEquiv (hY (g.base x))

theorem SettingPn.uniqueFactorizationMonoid_stalk_U (h : SettingPn k m U T j π) (u : U) :
    UniqueFactorizationMonoid (U.presheaf.stalk u) := by
  haveI := h.isOpenImmersion
  refine uniqueFactorizationMonoid_stalk_of_isOpenImmersion j (fun y => ?_) u
  haveI := Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k m y
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

theorem SettingPn.compactSpace_T (h : SettingPn k m U T j π) : CompactSpace T := by
  haveI := h.noetherianSpace_U
  haveI := isProper_of_isProjectiveMorphism π h.projective
  exact QuasiCompact.compactSpace_of_compactSpace π

theorem SettingPn.isIrreducible_fibre (h : SettingPn k m U T j π) (u : U) :
    IsIrreducible (π.base ⁻¹' {u}) := by
  have hc : ConnectedSpace (Scheme.Hom.fiber π u) := h.connected (U.residueField u) _
  haveI := h.smooth
  haveI : SmoothOfRelativeDimension 1 (pullback.snd π (U.fromSpecResidueField u)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback π _) h.smooth
  haveI hsm : Smooth (pullback.snd π (U.fromSpecResidueField u)) :=
    SmoothOfRelativeDimension.smooth 1 _
  haveI : IsIntegral (Scheme.Hom.fiber π u) :=
    @Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (U.residueField u) _ _
      (pullback.snd π (U.fromSpecResidueField u)) hsm hc
  haveI : IrreducibleSpace (Scheme.Hom.fiber π u) := inferInstance
  haveI : IrreducibleSpace (π.base ⁻¹' {u}) :=
    Function.Surjective.irreducibleSpace (Scheme.Hom.fiberHomeo π u).continuous
      (Scheme.Hom.fiberHomeo π u).surjective
  exact isIrreducible_iff_irreducibleSpace.mpr inferInstance

end KLOS.Ji

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.BaseU
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
public import StacksFrontier.AlgebraicGeometry.Duality.Lichtenbaum.VarietyTopCohomology

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron route F, generalised: the setting over an arbitrary base curve

`GSetting k Cb U T cb j π` is `KLOS.Neron.Setting` with `ℙ¹_k` replaced by a smooth projective
integral `k`-curve `cb : Cb ⟶ Spec k` (`Setting` is the case `Cb = ℙ¹`, `GSetting.ofSetting`).
The derived facts of `Setting` (`Neron/Easy/{TGeom,BaseU}.lean`) are reproved for `GSetting`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Descent.Lnt

open KLOS.Neron

/-- `π : T ⟶ U` smooth projective of relative dimension one with geometrically connected fibres,
`j : U ⟶ Cb` a nonempty proper open immersion into a smooth projective integral `k`-curve. -/
structure GSetting (k : Type u) [Field k] (Cb U T : Scheme.{u}) (cb : Cb ⟶ Spec (.of k))
    (j : U ⟶ Cb) (π : T ⟶ U) : Prop where
  cbIntegral : IsIntegral Cb
  cbSmooth : SmoothOfRelativeDimension 1 cb
  cbProjective : IsProjectiveMorphism cb
  isOpenImmersion : IsOpenImmersion j
  nonempty : Nonempty U
  notSurjective : ¬ Function.Surjective j
  smooth : SmoothOfRelativeDimension 1 π
  projective : IsProjectiveMorphism π
  connected : GeomConnectedFibres π

variable {k : Type u} [Field k] {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}

/-- `Setting` is the case `Cb = ℙ¹_k`. -/
theorem GSetting.ofSetting {j : U ⟶ P1 k} (h : Setting k U T j π) :
    GSetting k (P1 k) U T (P1.toSpec k) j π := by
  haveI : SmoothOfRelativeDimension 1 (P1.toSpec k) := by
    rw [P1.toSpec_eq]
    exact Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 1
  have hP : IsProjectiveHom (P1.toSpec k) := ⟨2, 𝟙 _, inferInstance, (Category.id_comp _).symm⟩
  exact ⟨inferInstance, inferInstance, isProjectiveMorphism_of_isProjectiveHom hP, h.isOpenImmersion,
    h.nonempty, h.notSurjective, h.smooth, h.projective, h.connected⟩

namespace GSetting

variable (h : GSetting k Cb U T cb j π)

include h

theorem smooth_cb : Smooth cb := by
  haveI := h.cbSmooth
  exact SmoothOfRelativeDimension.smooth 1 cb

theorem isProper_cb : IsProper cb := isProper_of_isProjectiveMorphism cb h.cbProjective

theorem isSeparated_cb : IsSeparated cb := by
  haveI := h.isProper_cb; infer_instance

theorem isRegular_Cb : IsRegular Cb := by
  haveI := h.smooth_cb
  exact isRegular_of_smooth_over_field cb

theorem isNormal_Cb : IsNormal Cb := isNormal_of_isRegular Cb h.isRegular_Cb

theorem isLocallyNoetherian_Cb : IsLocallyNoetherian Cb := by
  haveI := h.smooth_cb
  exact LocallyOfFiniteType.isLocallyNoetherian cb

theorem compactSpace_Cb : CompactSpace Cb := by
  haveI := h.isProper_cb
  exact QuasiCompact.compactSpace_of_compactSpace cb

theorem isNoetherian_Cb : IsNoetherian Cb := by
  haveI := h.isLocallyNoetherian_Cb
  haveI := h.compactSpace_Cb
  exact {}

theorem topologicalKrullDim_Cb : topologicalKrullDim Cb = 1 := by
  haveI := h.cbIntegral
  haveI := h.cbSmooth
  haveI : Nonempty Cb := inferInstance
  simpa using topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 1 cb

theorem smooth_toSpec : Smooth (π ≫ j ≫ cb) := by
  haveI := h.isOpenImmersion
  haveI := h.smooth_cb
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  infer_instance

theorem isRegular_T : IsRegular T :=
  haveI := h.smooth_toSpec
  isRegular_of_smooth_over_field (π ≫ j ≫ cb)

theorem locallyOfFiniteType_toSpec : LocallyOfFiniteType (π ≫ j ≫ cb) := by
  haveI := h.smooth_toSpec
  infer_instance

theorem isLocallyNoetherian_T : IsLocallyNoetherian T := by
  haveI := h.locallyOfFiniteType_toSpec
  exact LocallyOfFiniteType.isLocallyNoetherian (π ≫ j ≫ cb)

theorem isNormal_T : IsNormal T := isNormal_of_isRegular T h.isRegular_T

theorem isIntegral_U : IsIntegral U := by
  haveI := h.cbIntegral
  haveI := h.isOpenImmersion
  haveI := h.nonempty
  exact isIntegral_of_isOpenImmersion j

theorem connectedSpace_fibre (y : U) : ConnectedSpace (π.base ⁻¹' {y}) := by
  have hc : ConnectedSpace (Scheme.Hom.fiber π y) := h.connected (U.residueField y) _
  exact (Scheme.Hom.fiberHomeo π y).surjective.connectedSpace (Scheme.Hom.fiberHomeo π y).continuous

theorem surjective_base : Function.Surjective π.base := by
  intro y
  obtain ⟨⟨x, hx⟩⟩ := (h.connectedSpace_fibre y).toNonempty
  exact ⟨x, hx⟩

theorem connectedSpace_T : ConnectedSpace T := by
  haveI := h.isIntegral_U
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : PreconnectedSpace U := inferInstance
  haveI : PreconnectedSpace T := preconnectedSpace_of_isOpenMap_of_fibres π.base π.isOpenMap
    h.surjective_base fun y =>
      isPreconnected_iff_preconnectedSpace.mpr (h.connectedSpace_fibre y).toPreconnectedSpace
  exact { toNonempty := ⟨(h.surjective_base (Classical.choice h.nonempty)).choose⟩ }

theorem isIntegral_T : IsIntegral T := by
  haveI := h.isLocallyNoetherian_T
  haveI := h.isNormal_T
  haveI := h.connectedSpace_T
  exact Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal

theorem topologicalKrullDim_U_le : topologicalKrullDim U ≤ 1 := by
  haveI := h.isOpenImmersion
  exact j.isEmbedding.isInducing.topologicalKrullDim_le.trans h.topologicalKrullDim_Cb.le

theorem isLocallyNoetherian_U : IsLocallyNoetherian U := by
  haveI := h.isOpenImmersion
  haveI := h.smooth_cb
  haveI : LocallyOfFiniteType (j ≫ cb) := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (j ≫ cb)

theorem noetherianSpace_U : TopologicalSpace.NoetherianSpace U := by
  haveI := h.isOpenImmersion
  haveI := h.isNoetherian_Cb
  haveI : TopologicalSpace.NoetherianSpace Cb := IsNoetherian.noetherianSpace
  exact j.isEmbedding.isInducing.noetherianSpace

theorem compactSpace_T : CompactSpace T := by
  haveI := h.noetherianSpace_U
  haveI := isProper_of_isProjectiveMorphism π h.projective
  exact QuasiCompact.compactSpace_of_compactSpace π

end GSetting

end KLOS.Descent.Lnt

end

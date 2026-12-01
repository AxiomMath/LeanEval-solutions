module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.GSetting
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.RS06.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeSurface
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.Ample
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.SetupLemmas.ProjCompare
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.ResolveChain
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GraphLineProjectionFlat
public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.ModificationGlobalSections
public import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk

set_option maxSynthPendingDepth 3

/-!
# Lang–Néron route, node L2c: resolution of the normal model, Stein property, small leaves

* **(R1)** `exists_isResolution`: a normal projective surface over an algebraically closed field of
  characteristic `0` has a resolution in the sense of `KLOS.Lefschetz.RS06.IsResolution`
  (smooth projective, isomorphism over every regular open).  Replaces `ext_hironaka` in dimension 2.
* **(R2)** `bijective_app_resolution`: `π'_* 𝒪 = 𝒪` for a resolution of a normal variety.
* **(R3)** small leaves of `Model.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Descent.Lnt

open KLOS.Neron

/-! ### R3: small leaves -/

section Leaves

variable {k : Type u} [Field k] {Cb U T : Scheme.{u}} {cb : Cb ⟶ Spec (.of k)} {j : U ⟶ Cb} {π : T ⟶ U}

/-- The total space is nonempty (geometrically connected fibres are nonempty). -/
theorem nonempty_total (h : GSetting k Cb U T cb j π) : Nonempty T := by
  obtain ⟨u⟩ := h.nonempty
  have hc := h.connected (U.residueField u) (U.fromSpecResidueField u)
  haveI : Nonempty ((pullback π (U.fromSpecResidueField u) : Scheme.{u}) : Type u) :=
    hc.toNonempty
  exact ⟨(pullback.fst π (U.fromSpecResidueField u)).base (Classical.arbitrary _)⟩

/-- The map `π` of a `Setting` is surjective. -/
theorem surjective_of_setting (h : GSetting k Cb U T cb j π) : Function.Surjective π := by
  intro u
  have hc := h.connected (U.residueField u) (U.fromSpecResidueField u)
  haveI : Nonempty ((pullback π (U.fromSpecResidueField u) : Scheme.{u}) : Type u) :=
    hc.toNonempty
  refine ⟨(pullback.fst π (U.fromSpecResidueField u)).base (Classical.arbitrary _), ?_⟩
  have := congrArg (fun φ => φ.base (Classical.arbitrary
    ((pullback π (U.fromSpecResidueField u) : Scheme.{u}) : Type u))) (pullback.condition (f := π)
      (g := U.fromSpecResidueField u))
  simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
  rw [this]
  exact U.fromSpecResidueField_apply u _

/-- A scheme `S` containing `T` as `p⁻¹ U` is dominant over `ℙ¹`. -/
theorem isDominant_of_isPullback (h : GSetting k Cb U T cb j π) {S : Scheme.{u}} (p : S ⟶ Cb)
    (ι : T ⟶ S) (hpb : IsPullback ι π p j) : IsDominant p := by
  haveI := h.cbIntegral
  haveI := h.isOpenImmersion
  obtain ⟨u⟩ := h.nonempty
  have hdense : Dense (Set.range j.base) :=
    j.isOpenEmbedding.isOpen_range.dense ⟨_, ⟨u, rfl⟩⟩
  refine ⟨hdense.mono ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨t, rfl⟩ := surjective_of_setting h u
  refine ⟨ι.base t, ?_⟩
  have := congrArg (fun φ => φ.base t) hpb.w
  simpa using this

/-- An integral scheme dominant over `ℙ¹_k` is flat over it (Dedekind base). -/
theorem flat_of_isDominant_curve (h : GSetting k Cb U T cb j π) {S : Scheme.{u}} [IsIntegral S]
    (p : S ⟶ Cb) [IsDominant p] : Flat p := by
  haveI := h.cbIntegral
  refine Stacks.Chow.flat_of_isDominant_of_isBezout_stalk p fun x => ?_
  have hreg := h.isRegular_Cb.isRegularLocalRing_stalk x
  have hdim : ringKrullDim (Cb.presheaf.stalk x) ≤ 1 := by
    have h2 : topologicalKrullDim Cb = 1 := h.topologicalKrullDim_Cb
    have := ringKrullDim_stalk_le_topologicalKrullDim x
    exact this.trans h2.le
  haveI := hreg
  haveI : IsDomain (Cb.presheaf.stalk x) := IsRegularLocalRing.isDomain _
  haveI : IsNoetherianRing (Cb.presheaf.stalk x) := inferInstance
  by_cases hf : IsField (Cb.presheaf.stalk x)
  · letI := hf.toField
    infer_instance
  · have h1 : ringKrullDim (Cb.presheaf.stalk x) = 1 := by
      refine le_antisymm hdim ?_
      by_contra hlt
      have h0 : ringKrullDim (Cb.presheaf.stalk x) ≤ 0 := by
        have : ringKrullDim (Cb.presheaf.stalk x) < 1 := not_le.mp hlt
        generalize ringKrullDim (Cb.presheaf.stalk x) = d at this ⊢
        induction d using WithBot.recBotCoe with
        | bot => exact bot_le
        | coe d =>
          induction d using ENat.recTopCoe with
          | top => exact absurd this (by norm_cast)
          | coe n =>
            have : n < 1 := by exact_mod_cast this
            have : n = 0 := by omega
            subst this; exact le_rfl
      haveI : Ring.KrullDimLE 0 (Cb.presheaf.stalk x) := Ring.krullDimLE_iff.mpr h0
      exact hf (by first
        | exact (isField_iff_krullDimLE_zero (R := _)).mpr inferInstance
        | exact IsDomain.isField_of_krullDimLE_zero
        | exact Ring.KrullDimLE.isField_of_isDomain)
    have hdvr : IsDiscreteValuationRing (Cb.presheaf.stalk x) :=
      ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _ h1).out 1 3).mp hreg
    infer_instance

/-- The total space of `T` inside `S₁` is regular. -/
theorem isRegular_opensRange [CharZero k] [IsAlgClosed k] (h : GSetting k Cb U T cb j π) {S₁ : Scheme.{u}}
    (ι₁ : T ⟶ S₁) [IsOpenImmersion ι₁] : AlgebraicGeometry.IsRegular ι₁.opensRange.toScheme := by
  haveI := h.smooth_toSpec
  let e : ι₁.opensRange.toScheme ≅ T := ι₁.isoOpensRange.symm
  haveI := h.isLocallyNoetherian_T
  haveI : IsOpenImmersion e.hom := inferInstance
  haveI : IsLocallyNoetherian ι₁.opensRange.toScheme := isLocallyNoetherian_of_isOpenImmersion e.hom
  exact isRegular_of_iso e h.isRegular_T

end Leaves

/-! ### R2: Stein property -/

/-- **Leaf L2.4 (Stein, normal target).** -/
theorem bijective_app_resolution {k : Type u} [Field k] [IsAlgClosed k] {X Xt : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) {π' : Xt ⟶ X}
    (hπ : KLOS.Lefschetz.RS06.IsResolution f π') (W : X.Opens) :
    Function.Bijective (π'.app W).hom := by
  haveI := hπ.isIntegral
  haveI := hπ.isProper
  haveI := hπ.dominant
  haveI : IsIntegral X := hX.isIntegral
  haveI : AlgebraicGeometry.IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hb := hπ.birational
  have hfib : IsIso (π'.fiberToSpecResidueField (genericPoint X)) :=
    isIso_fiberToSpecResidueField_genericPoint_of_isBirational π' hb
  have hfibΓ : IsIso (π'.fiberToSpecResidueField (genericPoint X)).appTop := by
    have := hfib
    have hc0 : IsIso (π'.fiberToSpecResidueField (genericPoint X)).c :=
      PresheafedSpace.c_isIso_of_iso
        (π'.fiberToSpecResidueField (genericPoint X)).toPshHom
    have := hc0
    exact NatIso.isIso_app_of_isIso _ (Opposite.op ⊤)
  have hΓ : IsIso ((Scheme.ΓSpecIso (X.residueField (genericPoint X))).inv ≫
      (π'.fiberToSpecResidueField (genericPoint X)).appTop) := by
    have := hfibΓ
    infer_instance
  have hgen : ∀ x : Xt, x ∈ genericPoints Xt → π' x = genericPoint X := by
    intro x hx
    have hmem := hb.bijOn.mapsTo hx
    rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hmem
  have hc : IsIso π'.c := Stacks.SteinFactorization.isIso_c_of_isNormal π' hgen hΓ
  have := NatIso.isIso_app_of_isIso π'.c (Opposite.op W)
  exact (asIso (π'.c.app (Opposite.op W))).commRingCatIsoToRingEquiv.bijective

/-! ### R1: resolution isomorphic over the regular locus -/

private theorem isRegularLocalRing_of_normal_isDomain_dim_le_one'

    (B : Type u) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    (hnormal : IsIntegrallyClosed B) (hdim : ringKrullDim B ≤ 1) :
    IsRegularLocalRing B := by
  by_cases hfield : IsField B
  · let : Field B := hfield.toField
    infer_instance
  · have : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr hdim
    have hdimone : ringKrullDim B = 1 :=
      (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain).2 ⟨hfield, fun a ha => by
        rw [Ideal.radical_eq_sInf]
        apply le_sInf
        intro J hJ
        have haJ : a ∈ J := hJ.1 (Ideal.subset_span (by simp))
        have hJne : J ≠ ⊥ := fun he => ha (by simpa [he] using haJ)
        exact (IsLocalRing.eq_maximalIdeal (hJ.2.isMaximal_of_ne_bot hJne)).ge⟩
    have hinput : IsNoetherianRing B ∧ IsLocalRing B ∧ IsDomain B ∧
        IsIntegrallyClosed B ∧ ringKrullDim B = 1 :=
      ⟨inferInstance, inferInstance, inferInstance, hnormal, hdimone⟩
    have hout : IsRegularLocalRing B ∧ ringKrullDim B = 1 :=
      ((isDiscreteValuationRing_tfae B).out 5 3).mp hinput
    exact hout.1

/-- **R1.** Hironaka in dimension two, with the isomorphism over the regular locus. -/
theorem exists_isResolution {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (hX : NPVar X k f) (hdim : topologicalKrullDim X = 2) :
    ∃ (Xt : Scheme.{u}) (π : Xt ⟶ X), KLOS.Lefschetz.RS06.IsResolution f π := by
  haveI : IsIntegral X := hX.isIntegral
  haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
  haveI : IsProper f := isProper_of_isProjectiveHom hX.proj
  haveI hN : AlgebraicGeometry.IsNormal X := isNormal_of_isNormalScheme hX.normal
  have := locallyOfFiniteType_of_isProjectiveHom hX.proj
  have hexc : IsExcellent k := isExcellent_of_standard_classes_and_finiteType.{u, u}.1 k
  have hfin := finite_singularLocus_of_locallyOfFiniteType_of_isExcellent hexc f hdim.le
  have hloc : ∀ x ∈ singularLocus X,
      HasResolutionByNormalizedBlowUps (Spec (.of (X.presheaf.stalk x))) := by
    intro x hx
    have hst := (isNormal_iff_stalk_normal X).mp hN x
    have : IsLocallyNoetherian X := inferInstance
    have hexcx := isExcellent_stalk_of_locallyOfFiniteType hexc f x
    have : IsNoetherianRing (X.presheaf.stalk x) := hexcx.1.1
    have : IsDomain (X.presheaf.stalk x) := hst.1
    have : IsIntegrallyClosed (X.presheaf.stalk x) := hst.2
    have : IsNormalDomain (X.presheaf.stalk x) := ⟨hst.1, hst.2⟩
    have hle : ringKrullDim (X.presheaf.stalk x) ≤ 2 :=
      (ringKrullDim_stalk_le_topologicalKrullDim x).trans_eq hdim
    have h1 : ¬ ringKrullDim (X.presheaf.stalk x) ≤ 1 := fun h =>
      hx (isRegularLocalRing_of_normal_isDomain_dim_le_one' _ hst.2 h)
    exact hasResolutionByNormalizedBlowUps_of_isExcellent_of_ringKrullDim_eq_two _ hexcx
      (KLOS.HodgeRes.eq_two_of_le_two_of_not_le_one _ hle h1)
  obtain ⟨hY, Xt, π, hchain, hreg, hiso⟩ :=
    KLOS.Descent.Lnt.Copy.exists_chain_of_isNormal_of_singularLocus X hdim hfin hloc
  have hmod : IsModification π := isModification_of_normalizedBlowUpChain hdim hchain
  haveI : IsProper π := hmod.2.1
  haveI : IsIntegral Xt := hmod.2.2
  haveI : IsLocallyNoetherian X := inferInstance
  haveI : IsLocallyNoetherian Xt := LocallyOfFiniteType.isLocallyNoetherian π
  haveI : CompactSpace Xt := QuasiCompact.compactSpace_of_compactSpace π
  haveI : IsNoetherian Xt := {}
  have hdt : topologicalKrullDim Xt = 2 :=
    (hmod.1.topologicalKrullDim_eq_of_isClosedMap π.isClosedMap).trans hdim
  haveI : IsProper (π ≫ f) := inferInstance
  obtain ⟨G, hGinv, hGamp, -⟩ := KLOS.HodgeRes.exc_of_chain hX hdim hchain hdt.le
  obtain ⟨H, hHinv, hH⟩ := hX.exists_ample_aux
  have hHamp : Stacks.Ample.IsAmple X H := (Stacks.AmpleBridge.isAmple_iff_isAmple X H).mpr hH
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple π G H hGamp hHamp
  have hnm := hn (max n 1) (le_max_left _ _)
  haveI hinv : SheafOfModules.IsInvertible Xt.presheaf Xt.ringCatSheaf.2
      (Stacks.AmplePullbackPart1.tensorPullbackPowModule π G H (max n 1)) := inferInstance
  have hproj : IsProjectiveMorphism (π ≫ f) :=
    Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.isProjectiveMorphism_of_isAmple (π ≫ f) _ hnm
  refine ⟨Xt, π, ⟨inferInstance, inferInstance, ?_, isProjectiveHom_of_isProjectiveMorphism hproj,
    inferInstance, hmod.1.isDominant, hmod.1, ?_⟩⟩
  · exact smooth_of_isRegular_over_perfectField (π ≫ f) hreg
  · intro V hV
    refine hiso V fun y hy hsing => ?_
    exact hsing (Copy.isRegularLocalRing_of_isRegular_opens V hV y hy)

end KLOS.Descent.Lnt

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines.SpreadPicAux1
public import StacksFrontier.AlgebraicGeometry.ModuleLimits.InvertibleUnconditional
public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleFinitePresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite

set_option maxSynthPendingDepth 3

/-!
# Pic commutes with the limit `Spec K = lim Spec R_h` (helper for `SpreadPic`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Ji.SpreadPic

variable {R : Type u} [CommRing R] [IsDomain R] {T' T1 : Scheme.{u}}
  (q : T' ⟶ Spec (CommRingCat.of R)) [QuasiCompact q] [QuasiSeparated q]
  (ρ' : T1 ⟶ T') (q1 : T1 ⟶ Spec (CommRingCat.of (FractionRing R)))
  (sq : IsPullback ρ' q1 q (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))))

include q1 sq in
theorem exists_stage_pic_vanish (x : T'.picardGroup)
    (hx : pullbackPicardHom ρ' x = 0) :
    ∃ j : Idx R, pullbackPicardHom (stageHom q j) x = 0 := by
  let i0 : Idx R := ⟨1, one_ne_zero⟩
  obtain ⟨A, hA, hAx⟩ := exists_picardClass_eq ((stage q).obj i0).presheaf
    ((stage q).obj i0).ringCatIsSheaf (pullbackPicardHom (stageHom q i0) x)
  let c := coneT1 q ρ' q1 sq
  have hc := isLimitConeT1 q ρ' q1 sq
  have h1 : pullbackPicardClass (c.π.app i0) A hA = 0 := by
    have := pullbackPicardHom_picardClass (c.π.app i0) A hA
    have hAx' : ((stage q).obj i0).picardClass A hA = pullbackPicardHom (stageHom q i0) x := hAx
    rw [← this, hAx']
    rw [← pullbackPicardHom_comp_apply, coneT1_stageHom]
    exact hx
  have hAfp : A.IsFinitePresentation :=
    Stacks.SheafOfModules.isFinitePresentation_of_isInvertible_ringedSpace _ A hA
  have hOfp : (SheafOfModules.unit ((stage q).obj i0).ringCatSheaf).IsFinitePresentation :=
    inferInstance
  have h2 := (pullbackPicardClass_eq_zero_iff (c.π.app i0) A hA).mp h1
  obtain ⟨e⟩ := h2
  have e' : (Scheme.Modules.pullback (c.π.app i0)).obj A ≅
      (Scheme.Modules.pullback (c.π.app i0)).obj
        (SheafOfModules.unit ((stage q).obj i0).ringCatSheaf) :=
    e ≪≫ (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso (c.π.app i0).toLRSHom.toShHom).symm
  obtain ⟨j, f, ⟨e2⟩⟩ := Stacks.AlgebraicGeometry.ModuleLimits.exists_iso_pullback_of_isLimit
    (stage q) c hc i0 A _ hAfp hOfp ⟨e'⟩
  refine ⟨j, ?_⟩
  have h3 : pullbackPicardClass ((stage q).map f) A hA = 0 := by
    exact (pullbackPicardClass_eq_zero_iff ((stage q).map f) A hA).mpr
      ⟨e2 ≪≫ RingedSpaceModuleAdjunction.modulePullbackObjUnitIso ((stage q).map f).toLRSHom.toShHom⟩
  have := pullbackPicardHom_picardClass ((stage q).map f) A hA
  rw [h3] at this
  have hAx' : ((stage q).obj i0).picardClass A hA = pullbackPicardHom (stageHom q i0) x := hAx
  rw [hAx', ← pullbackPicardHom_comp_apply, stage_map_stageHom] at this
  exact this

omit [QuasiCompact q] [QuasiSeparated q] in
theorem range_stageHom (i : Idx R) :
    Set.range (stageHom q i) =
      Set.range (q ⁻¹ᵁ (PrimeSpectrum.basicOpen i.val :
        (Spec (CommRingCat.of R)).Opens)).ι := by
  rw [Scheme.Opens.range_ι]
  change Set.range (pullback.snd (toBase i) q) = _
  rw [Scheme.Pullback.range_snd]
  have h := Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) i.val
  have h2 : Set.range (toBase i) = (PrimeSpectrum.basicOpen i.val : Set (PrimeSpectrum R)) := by
    have := congrArg (fun U : (Spec (CommRingCat.of R)).Opens => (U : Set (Spec (CommRingCat.of R)))) h
    simp only [Scheme.Hom.coe_opensRange] at this
    exact this
  rw [h2]
  rfl

omit [QuasiCompact q] [QuasiSeparated q] in
theorem pic_vanish_of_stage {x : T'.picardGroup} {i : Idx R}
    (h : pullbackPicardHom (stageHom q i) x = 0) :
    pullbackPicardHom (q ⁻¹ᵁ (PrimeSpectrum.basicOpen i.val :
      (Spec (CommRingCat.of R)).Opens)).ι x = 0 := by
  let U := q ⁻¹ᵁ (PrimeSpectrum.basicOpen i.val : (Spec (CommRingCat.of R)).Opens)
  have : IsOpenImmersion U.ι := inferInstance
  let e : (stage q).obj i ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq (stageHom q i) U.ι
    (range_stageHom q i)
  have he : e.hom ≫ U.ι = stageHom q i := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  rw [← he, pullbackPicardHom_comp_apply] at h
  have := congrArg (pullbackPicardHom e.inv) h
  rw [← pullbackPicardHom_comp_apply, e.inv_hom_id, pullbackPicardHom_id] at this
  simpa using this

end KLOS.Ji.SpreadPic

end

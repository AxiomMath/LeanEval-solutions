module

public import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.PoincareSpreadStage

set_option maxSynthPendingDepth 3

/-!
# Spreading out a line bundle (EGA IV₃ 8.5.2 / Stacks 0B8W), general form

`exists_spread_picard`: let `X → Spec B` be of finite presentation (lfp, quasi-compact,
quasi-separated), `S ⊆ B` a submonoid, `B_S = S⁻¹B`, and `X_S = X ×_B Spec B_S`.  Then every line
bundle `M` on `X_S` extends to `X_s = X ×_B Spec B[1/s]` for some `s ∈ S`: `M = N|_{X_S}`.

This is the single place where the limit argument `X_S = lim_{s ∈ S} X_s` (Pic commutes with
cofiltered limits of qcqs schemes with affine transition maps) is used in the L2 / Poincaré-bundle
route (`RelPicR2_L2`), and it is stated for an arbitrary ring `B` and arbitrary `X`, `Y` (e.g.
`X := T_B ×_B 𝒥_B`), so it can be used for any family of line bundles, e.g. relative Picard /
Poincaré-type bundles over a base that is not `k[X]_f`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

/-- **Line bundles spread out (EGA IV₃ 8.5.2(i) / Stacks 0B8W).**  Proof: `Spec B_S = lim_{s∈S} Spec B[1/s]`
is a cofiltered limit with affine transition maps, hence so is `X_S = lim X_s` (`PS.isLimitStageCone`);
an invertible module on the limit is the pullback of an invertible module at some stage
(`PS.exists_stage_picard`, from `ModuleLimits.exists_isInvertible_pullback_iso_of_isLimit`), and the
stage is compared with any other model `X_s` of the pullback. -/
theorem exists_spread_picard {B : Type u} [CommRing B] (S : Submonoid B) {BS : Type u}
    [CommRing BS] [Algebra B BS] [IsLocalization S BS] {X XS : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of B)) [LocallyOfFinitePresentation q] [QuasiCompact q]
    [QuasiSeparated q] (qS : XS ⟶ Spec (CommRingCat.of BS)) (pS : XS ⟶ X)
    (hS : IsPullback pS qS q (Spec.map (CommRingCat.ofHom (algebraMap B BS))))
    (M : XS.picardGroup) :
    ∃ s ∈ S, ∀ {Bs : Type u} [CommRing Bs] [Algebra B Bs] [IsLocalization.Away s Bs]
      (ρ : Bs →+* BS), ρ.comp (algebraMap B Bs) = algebraMap B BS →
      ∀ {Xs : Scheme.{u}} (qs : Xs ⟶ Spec (CommRingCat.of Bs)) (ps : Xs ⟶ X),
        IsPullback ps qs q (Spec.map (CommRingCat.ofHom (algebraMap B Bs))) →
        ∀ (u : XS ⟶ Xs), u ≫ ps = pS → u ≫ qs = qS ≫ Spec.map (CommRingCat.ofHom ρ) →
          ∃ N : Xs.picardGroup, pullbackPicardHom u N = M := by
  let e : XS ≅ (PS.stageCone S BS q).pt := hS.isoPullback
  have he1 : e.hom ≫ pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap B BS))) = pS :=
    hS.isoPullback_hom_fst
  have he2 : e.hom ≫ pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap B BS))) = qS :=
    hS.isoPullback_hom_snd
  obtain ⟨i, N0, hN0⟩ := PS.exists_stage_picard S BS q (pullbackPicardHom e.inv M)
  refine ⟨i.unop.1, i.unop.2, ?_⟩
  intro Bs _ _ _ ρ hρ Xs qs ps hs' u hu1 hu2
  set s : B := i.unop.1 with hs_def
  -- the canonical map `B[1/s] → B_s`
  let lam : Localization.Away s →+* Bs :=
    IsLocalization.Away.lift (S := Localization.Away s) (g := algebraMap B Bs) s
      (IsLocalization.Away.algebraMap_isUnit s)
  have hlam : lam.comp (algebraMap B (Localization.Away s)) = algebraMap B Bs :=
    IsLocalization.Away.lift_comp _ _
  have hcond : ps ≫ q = (qs ≫ Spec.map (CommRingCat.ofHom lam)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away s))) := by
    rw [Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap B (Localization.Away s)) ≫ CommRingCat.ofHom lam =
        CommRingCat.ofHom (algebraMap B Bs) :=
      CommRingCat.hom_ext hlam
    rw [this]
    exact hs'.w
  let θ : Xs ⟶ (PS.stageDiagram S q).obj i :=
    pullback.lift ps (qs ≫ Spec.map (CommRingCat.ofHom lam)) hcond
  have hθ : u ≫ θ = e.hom ≫ (PS.stageCone S BS q).π.app i := by
    have hf : (PS.stageCone S BS q).π.app i ≫ pullback.fst q (Spec.map (CommRingCat.ofHom
        (algebraMap B (Localization.Away s)))) =
        pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap B BS))) :=
      (FibreProductLimit.cone_π_app_fst _ _ _ _ _ _ i).trans (Category.comp_id _)
    have hs2 : (PS.stageCone S BS q).π.app i ≫ pullback.snd q (Spec.map (CommRingCat.ofHom
        (algebraMap B (Localization.Away s)))) =
        pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap B BS))) ≫
          Spec.map (CommRingCat.ofHom (PS.toBS BS i.unop)) :=
      FibreProductLimit.cone_π_app_snd _ _ _ _ _ _ i
    have hθ1 : θ ≫ pullback.fst q (Spec.map (CommRingCat.ofHom
        (algebraMap B (Localization.Away s)))) = ps := pullback.lift_fst _ _ _
    have hθ2 : θ ≫ pullback.snd q (Spec.map (CommRingCat.ofHom
        (algebraMap B (Localization.Away s)))) = qs ≫ Spec.map (CommRingCat.ofHom lam) :=
      pullback.lift_snd _ _ _
    have hring : CommRingCat.ofHom lam ≫ CommRingCat.ofHom ρ = CommRingCat.ofHom (PS.toBS BS i.unop) := by
      refine CommRingCat.hom_ext ?_
      refine IsLocalization.ringHom_ext (Submonoid.powers s) ?_
      show (ρ.comp lam).comp _ = _
      rw [RingHom.comp_assoc, hlam, hρ]
      exact (PS.toBS_comp BS i.unop).symm
    refine pullback.hom_ext ?_ ?_
    · calc _ = u ≫ (θ ≫ pullback.fst q (Spec.map (CommRingCat.ofHom
              (algebraMap B (Localization.Away s))))) := Category.assoc _ _ _
        _ = u ≫ ps := congrArg (u ≫ ·) hθ1
        _ = pS := hu1
        _ = e.hom ≫ pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap B BS))) := he1.symm
        _ = e.hom ≫ ((PS.stageCone S BS q).π.app i ≫ pullback.fst q (Spec.map (CommRingCat.ofHom
              (algebraMap B (Localization.Away s))))) := congrArg (e.hom ≫ ·) hf.symm
        _ = _ := (Category.assoc _ _ _).symm
    · calc _ = u ≫ (θ ≫ pullback.snd q (Spec.map (CommRingCat.ofHom
              (algebraMap B (Localization.Away s))))) := Category.assoc _ _ _
        _ = u ≫ (qs ≫ Spec.map (CommRingCat.ofHom lam)) := congrArg (u ≫ ·) hθ2
        _ = (u ≫ qs) ≫ Spec.map (CommRingCat.ofHom lam) := (Category.assoc _ _ _).symm
        _ = (qS ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ Spec.map (CommRingCat.ofHom lam) :=
            congrArg (· ≫ _) hu2
        _ = qS ≫ Spec.map (CommRingCat.ofHom (PS.toBS BS i.unop)) := by
            rw [Category.assoc, ← Spec.map_comp, hring]
        _ = (e.hom ≫ pullback.snd q (Spec.map (CommRingCat.ofHom (algebraMap B BS)))) ≫
              Spec.map (CommRingCat.ofHom (PS.toBS BS i.unop)) := by rw [he2]
        _ = e.hom ≫ ((PS.stageCone S BS q).π.app i ≫ pullback.snd q (Spec.map (CommRingCat.ofHom
              (algebraMap B (Localization.Away s))))) :=
            (Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) hs2.symm)
        _ = _ := (Category.assoc _ _ _).symm
  refine ⟨pullbackPicardHom θ N0, ?_⟩
  rw [← pullbackPicardHom_comp_apply, hθ, pullbackPicardHom_comp_apply, hN0,
    ← pullbackPicardHom_comp_apply, e.hom_inv_id, pullbackPicardHom_id]
  rfl

end KLOS.Neron.Spec.R2

end

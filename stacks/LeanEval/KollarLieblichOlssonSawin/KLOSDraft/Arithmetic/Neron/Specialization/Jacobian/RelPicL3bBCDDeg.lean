module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bBCDDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3a

set_option maxSynthPendingDepth 3

/-!
# Steps B, C, D of `badLocus_isConstructible`

Notation: `Y = Spec B`, `𝒥_B = restrictGrpObj B 𝒥`, `S = 𝒥_B ×_Y 𝒥_B`, `T_S = T_B ×_Y S`,
`N = g₁^*PB - g₂^*PB ∈ Pic T_S` (`gᵢ : T_S → T_B ×_Y 𝒥_B` via the i-th projection of `S`).

* (B) `N` has degree `0` on every fibre of `T_S → S`;
* (C) the bad locus is the image in `Spec B` of `Z ∖ Δ`, `Z = {s | N|_{T_s} = 0}` (closed by leaf A),
  `Δ` the diagonal;
* (D) Chevalley.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Topology
  Stacks.SheafOfModules KLOS.Neron.Spec

universe u

namespace KLOS.Neron.Spec.R2.BCD

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec

section Setup

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}
  {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
  {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
  (P : PoincareData c' π 𝒥)

/-- The fibre degree of `PB` vanishes at every point of `𝒥_B`. -/
theorem degF_JB_zero (h : Setting k U T j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
    [SmoothOfRelativeDimension 1 π] [IsProper π]
    (y : (JB P).left) : KLOS.Neron.Spec.R2.degF c' π 𝒥 P.cov.B P.PB y = 0 := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI := isDomain_away hf'
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  haveI : Module.Flat (Localization.Away f') (Localization.Away P.cov.a) :=
    IsLocalization.flat _ (Submonoid.powers P.cov.a)
  haveI : Module.Flat (Localization.Away f') P.cov.B :=
    Module.Flat.trans (Localization.Away f') (Localization.Away P.cov.a) P.cov.B
  haveI : Algebra.FiniteType (Localization.Away f') P.cov.B :=
    Algebra.FiniteType.trans (S := Localization.Away P.cov.a) inferInstance inferInstance
  set t : Spec (CommRingCat.of P.cov.B) := (JB P).hom y with ht
  obtain ⟨φ, hφ⟩ := Spec.map_surjective.{u}
    ((Spec (CommRingCat.of P.cov.B)).fromSpecResidueField t)
  have hpt : Spec.map φ (IsLocalRing.closedPoint _) = t := by
    rw [hφ]; exact Scheme.fromSpecResidueField_apply _ _
  have hconn := R2.isPreconnected_fibre_restrict_aux (A := Localization.Away f') 𝒥 φ.hom t hpt
  have hconst := (R2.isLocallyConstant_degF c' π 𝒥 P.cov.B P.PB).apply_eq_of_isPreconnected
    hconn (x := y) (y := R2.unitPt 𝒥 P.cov.B t) rfl
    (by show (JB P).hom.base (R2.unitPt 𝒥 P.cov.B t) = t
        exact congrArg (fun w => w.base t) (R2.unitPt_comp 𝒥 P.cov.B))
  rw [hconst]
  obtain ⟨L', _, β', hinj, hess, hspec⟩ := R2.exists_generic_fieldPoint
    (A := Localization.Away f') (B := P.cov.B) t
  have hgood := (P.generic β' hinj hess).1 1
  rw [R2.cls_mem_iff c' π 𝒥 P.cov.B P.PB β' 1, R2.degF_eq_unit c' π 𝒥 P.cov.B P.PB β' 1] at hgood
  have hc := (R2.isLocallyConstant_degF c' π 𝒥 P.cov.B P.PB).continuous
  have hg : Continuous (fun t => KLOS.Neron.Spec.R2.degF c' π 𝒥 P.cov.B P.PB
      (R2.unitPt 𝒥 P.cov.B t)) := hc.comp (Scheme.Hom.continuous _)
  have := (hspec.map hg).eq
  exact this.symm.trans hgood

theorem isPullback_g1 :
    IsPullback (g1 P) (fS P) (R2.sX c' π 𝒥 P.cov.B) (pullback.fst _ _) := by
  have hout : IsPullback (g1 P ≫ pullback.fst _ _) (fS P)
      (relπ c' π (algebraMap (Localization.Away f') P.cov.B)) (sY P) := by
    have e : g1 P ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [e]; exact IsPullback.of_hasPullback _ _
  have hcomm : g1 P ≫ R2.sX c' π 𝒥 P.cov.B = fS P ≫ pullback.fst _ _ := by
    unfold g1 fS R2.sX; exact pullback.lift_snd _ _ _
  exact IsPullback.of_right hout hcomm (IsPullback.of_hasPullback _ _)

theorem isPullback_g2 :
    IsPullback (g2 P) (fS P) (R2.sX c' π 𝒥 P.cov.B) (pullback.snd _ _) := by
  have hout : IsPullback (g2 P ≫ pullback.fst _ _) (fS P)
      (relπ c' π (algebraMap (Localization.Away f') P.cov.B))
      (pullback.snd _ _ ≫ (JB P).hom) := by
    have e : g2 P ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [e]
    have e2 : sY P = pullback.snd _ _ ≫ (JB P).hom := by
      unfold sY
      rw [pullback.condition]
    rw [← e2]; exact IsPullback.of_hasPullback _ _
  have hcomm : g2 P ≫ R2.sX c' π 𝒥 P.cov.B = fS P ≫ pullback.snd _ _ := by
    unfold g2 fS R2.sX; exact pullback.lift_snd _ _ _
  exact IsPullback.of_right hout hcomm (IsPullback.of_hasPullback _ _)

theorem fibre_pb_mem (h : Setting k U T j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
    (s : SS P) (pr : SS P ⟶ (JB P).left) (g : TS P ⟶ prodScheme c' π 𝒥 P.cov.B)
    (hpb : IsPullback g (fS P) (R2.sX c' π 𝒥 P.cov.B) pr)
    (hz : ∀ y, ∀ [SmoothOfRelativeDimension 1 π] [IsProper π],
      KLOS.Neron.Spec.R2.degF c' π 𝒥 P.cov.B P.PB y = 0) :
    pullbackPicardHom ((fS P).fiberι s) (pullbackPicardHom g P.PB) ∈
      picDegZero ((fS P).fiberToSpecResidueField s) := by
  haveI := h.smooth
  haveI : SmoothOfRelativeDimension 1 π := h.smooth
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  obtain ⟨h1, h2, h3⟩ := fS_hyps P h
  obtain ⟨h1', h2', h3'⟩ := R2.Geom.fibre_hyps (fS P) h1 h2 h3 s
  haveI := h1'
  haveI : IsProper ((fS P).fiberToSpecResidueField s) := isProper_of_isProjectiveMorphism _ h2'
  haveI : SmoothOfRelativeDimension 1 (pullback.snd (fS P) ((SS P).fromSpecResidueField s)) := h1'
  haveI : IsProper (pullback.snd (fS P) ((SS P).fromSpecResidueField s)) :=
    isProper_of_isProjectiveMorphism _ h2'
  haveI := R2.smooth_sX c' π 𝒥 P.cov.B
  haveI := R2.isProper_sX c' π 𝒥 P.cov.B
  rw [← pullbackPicardHom_comp_apply]
  have hp := (IsPullback.of_hasPullback (fS P) ((SS P).fromSpecResidueField s)).paste_horiz hpb
  exact (@R2.mem_picDegZero_iff_of_isPullback _ _ _ _ _ _ _ _ _ _ _ hp h1'
    (isProper_of_isProjectiveMorphism _ h2') P.PB).2 (hz _)

/-- **(B)** `N` has degree `0` on every fibre of `T_S → S`. -/
theorem Nb_deg (h : Setting k U T j π) [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] :
    ∀ s : SS P, pullbackPicardHom ((fS P).fiberι s) (Nb P) ∈
      picDegZero ((fS P).fiberToSpecResidueField s) := by
  intro s
  have hz : ∀ y, ∀ [SmoothOfRelativeDimension 1 π] [IsProper π],
      KLOS.Neron.Spec.R2.degF c' π 𝒥 P.cov.B P.PB y = 0 := fun y => degF_JB_zero P h y
  unfold Nb
  rw [map_sub]
  exact sub_mem (fibre_pb_mem P h s _ _ (isPullback_g1 P) hz)
    (fibre_pb_mem P h s _ _ (isPullback_g2 P) hz)


end Setup

end KLOS.Neron.Spec.R2.BCD

end

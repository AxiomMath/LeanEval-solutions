module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3a_Hom
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL4Aux
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicL3cG1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GDegreeConstancy
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2_ExportAdd

set_option maxSynthPendingDepth 3

/-!
# Degree zero of `cls` at all field points from the generic ones
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

open KLOS.Descent.Lnt (GSetting)

universe u

namespace KLOS.Neron.Spec.G.R2.Export

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)
open KLOS.Neron.Spec (PtsAt EssFT)
open KLOS.Neron.Spec.G.R2.L4Aux
open KLOS.Neron.Spec.G.R2

variable {k : Type u} [Field k] {U T : Scheme.{u}} {Cb : Scheme.{u}} {cb : Cb ⟶ Spec (CommRingCat.of k)}
  {j : U ⟶ Cb} {π : T ⟶ U}
  {Ab' : Type u} [CommRing Ab'] [Algebra k Ab'] [IsGBase k Ab'] (c' : Chart (j ≫ cb) Ab')
  (𝒥 : Over (Spec (CommRingCat.of (Ab')))) [GrpObj 𝒥]

/-- Converse of `pullback_mem_picDegZero`: degree `0` can be checked after a field extension. -/
theorem mem_picDegZero_of_pullback_mem [SmoothOfRelativeDimension 1 π] [IsProper π]
    {L M : Type u} [Field L] [Field M]
    {ψ : Ab' →+* L} {ψ' : Ab' →+* M} (ρ : L →+* M)
    (h : ρ.comp ψ = ψ') (x : (baseFibre c' π ψ).picardGroup)
    (hx : pullbackPicardHom (baseFibreMap c' π ρ h) x ∈ picDegZero (baseFibreπ c' π ψ')) :
    x ∈ picDegZero (baseFibreπ c' π ψ) := by
  have hdim := DegConst.topologicalKrullDim_fiber_le_one_of_smooth π
  haveI hp : IsProper (baseFibreπ c' π ψ) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hp' : IsProper (baseFibreπ c' π ψ') := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hsm := DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ) ≫ c'.ι)
  haveI hsm' := DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ') ≫ c'.ι)
  have hd : topologicalKrullDim (baseFibre c' π ψ) ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π _) hsm
  have hd' : topologicalKrullDim (baseFibre c' π ψ') ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π _) hsm'
  letI : Algebra L M := ρ.toAlgebra
  have hP : IsPullback (baseFibreMap c' π ρ h) (baseFibreπ c' π ψ') (baseFibreπ c' π ψ)
      (Spec.map (CommRingCat.ofHom (algebraMap L M))) := isPullback_baseFibreMap c' π ρ h
  have e := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isPullback L M _ _ _ hP hd hd' x
  rw [picDegZero] at hx ⊢
  simp only [AddSubgroup.mem_iInf] at hx ⊢
  intro hp'' hd''
  rw [AddMonoidHom.mem_ker]
  have := hx hp' hd'
  rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass] at this
  exact e.symm.trans this

theorem cls_degZero_of_generic [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥] (h : GSetting k Cb U T cb j π)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup)
    (hgen : ∀ {L : Type u} [Field L] (ψ : Ab' →+* L), Function.Injective ψ → EssFT ψ →
      ∀ y : PtsAt 𝒥 ψ, clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ))
    {L : Type u} [Field L] (ψ : Ab' →+* L) (y : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ) := by
  haveI := h.smooth
  haveI : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI : IsSeparated π := inferInstance
  haveI : QuasiSeparated π := IsSeparated.instQuasiSeparated π
  show cls c' π 𝒥 PB' ψ y ∈ picDegZero (baseFibreπ c' π (ψ.comp (algebraMap Ab' Ab')))
  rw [cls_mem_iff c' π 𝒥 Ab' PB' ψ y, degF_eq_unit c' π 𝒥 Ab' PB' ψ y]
  obtain ⟨L', _, β', hinj, hess, hspec⟩ := exists_generic_fieldPoint (A := Ab')
    (B := Ab') (Spec.map (CommRingCat.ofHom ψ) (IsLocalRing.closedPoint L))
  have hgood := hgen (β'.comp (algebraMap Ab' Ab')) hinj hess 1
  change cls c' π 𝒥 PB' β' 1 ∈ _ at hgood
  rw [cls_mem_iff c' π 𝒥 Ab' PB' β' 1, degF_eq_unit c' π 𝒥 Ab' PB' β' 1] at hgood
  have hc := (isLocallyConstant_degF c' π 𝒥 Ab' PB').continuous
  have hg : Continuous (fun t => degF c' π 𝒥 Ab' PB' (unitPt 𝒥 Ab' t)) :=
    hc.comp (Scheme.Hom.continuous _)
  have := (hspec.map hg).eq
  exact this.symm.trans hgood

theorem cls_degZero_of_descent_aux [IsCommMonObj 𝒥] [IsAbelianScheme 𝒥]
    (h : GSetting k Cb U T cb j π) (P : PoincareData c' π 𝒥)
    (PB' : (prodScheme c' π 𝒥 Ab').picardGroup) (hPB : IsDescentOf c' 𝒥 P PB')
    {L : Type u} [Field L] (ψ : Ab' →+* L) (y : PtsAt 𝒥 ψ) :
    clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y ∈ picDegZero (baseFibreπ c' π ψ) := by
  haveI : IsProper π := isProper_of_isProjectiveMorphism π h.projective
  haveI := h.smooth
  refine cls_degZero_of_generic c' 𝒥 h PB' ?_ ψ y
  intro L _ ψ hinj hess y
  obtain ⟨L', _, ρ, β, hβ, hfin⟩ := exists_lift_cover c' 𝒥 P ψ hinj
  have hρ : ρ.comp ψ = β.comp (algebraMap Ab' P.cov.B) := hβ.symm
  have hψ'inj : Function.Injective (β.comp (algebraMap Ab' P.cov.B)) := by
    rw [hβ]; exact ρ.injective.comp hinj
  have hψ'ess : EssFT (β.comp (algebraMap Ab' P.cov.B)) := by
    rw [hβ]; exact essFT_comp ψ ρ hess (essFT_of_finite ρ hfin)
  have hgood := (P.generic β hψ'inj hψ'ess).1 (PtsAt.map 𝒥 ρ hρ y)
  have e1 := clsFor_cover c' 𝒥 P PB' hPB β _ rfl (PtsAt.map 𝒥 ρ hρ y) rfl
  have e2 := clsFor_baseChange c' 𝒥 PB' ψ ρ (β.comp (algebraMap Ab' P.cov.B)) ψ
    (β.comp (algebraMap Ab' P.cov.B)) (RingHom.comp_id ψ) hρ hβ rfl y
  have e3 : cls c' π 𝒥 P.PB β (PtsAt.map 𝒥 ρ hρ y) =
      pullbackPicardHom (baseFibreMap c' π ρ hρ) (clsFor c' π 𝒥 PB' ψ ψ (RingHom.comp_id ψ) y) :=
    e1.trans e2
  rw [e3] at hgood
  exact mem_picDegZero_of_pullback_mem c' ρ hρ _ hgood

end KLOS.Neron.Spec.G.R2.Export

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelAJDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3cG1a
public import StacksFrontier.AlgebraicGeometry.Picard.Jacobian.DegreeBaseChange

set_option maxSynthPendingDepth 3

/-!
# G1 helpers: compatibility of `cls_β` with field extensions

For `β₁ : B → L` and a field extension `ρ : L → M`, the classifying map of `β = ρ ∘ β₁` at the
extended point `ρ_* b₁` is the pullback along `T_M ⟶ T_L` of the classifying class of `b₁`
(`cls_map`).  Also: pullback to `T_M` preserves degree `0` (`pullback_mem_picDegZero`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U)
  (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
  {R : Type u} [CommRing R] [Algebra (Localization.Away f) R] {L M : Type u} [Field L] [Field M]

theorem clsMap_map (β₁ : R →+* L) (ρ : L →+* M)
    (b₁ : PtsAt 𝒥 (β₁.comp (algebraMap (Localization.Away f) R)))
    (b : PtsAt 𝒥 ((ρ.comp β₁).comp (algebraMap (Localization.Away f) R)))
    (hb : PtsAt.map 𝒥 ρ (RingHom.comp_assoc _ β₁ ρ).symm b₁ = b) :
    clsMap c π 𝒥 (ρ.comp β₁) b = baseFibreMap c π ρ (RingHom.comp_assoc _ β₁ ρ).symm ≫ clsMap c π 𝒥 β₁ b₁ := by
  subst hb
  have hw : (restrictPts 𝒥 (ρ.comp β₁)).symm (PtsAt.map 𝒥 ρ (RingHom.comp_assoc _ β₁ ρ).symm b₁) =
      PtsAt.map (restrictGrpObj R 𝒥) ρ rfl ((restrictPts 𝒥 β₁).symm b₁) := by
    apply (restrictPts 𝒥 (ρ.comp β₁)).injective
    rw [MulEquiv.apply_symm_apply, KLOS.MordellWeil.Weak.Spreading.restrictPts_map,
      MulEquiv.apply_symm_apply]
  have hwl : (PtsAt.map (restrictGrpObj R 𝒥) ρ rfl ((restrictPts 𝒥 β₁).symm b₁)).left =
      Spec.map (CommRingCat.ofHom ρ) ≫ ((restrictPts 𝒥 β₁).symm b₁).left := rfl
  unfold clsMap
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
    unfold clsAux
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc]
      rw [baseFibreMap_ι]
    · simp only [pullback.lift_snd, Category.assoc]
      rw [← Category.assoc, baseFibreMap_π c π ρ (RingHom.comp_assoc _ β₁ ρ).symm, Category.assoc, ← Spec.map_comp]
      rfl
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd, hw, hwl, ← Category.assoc (baseFibreMap c π ρ (RingHom.comp_assoc _ β₁ ρ).symm),
      baseFibreMap_π c π ρ (RingHom.comp_assoc _ β₁ ρ).symm, Category.assoc]

theorem cls_map (PB : (prodScheme c π 𝒥 R).picardGroup) (β₁ : R →+* L) (ρ : L →+* M)
    (b₁ : PtsAt 𝒥 (β₁.comp (algebraMap (Localization.Away f) R)))
    (b : PtsAt 𝒥 ((ρ.comp β₁).comp (algebraMap (Localization.Away f) R)))
    (hb : PtsAt.map 𝒥 ρ (RingHom.comp_assoc _ β₁ ρ).symm b₁ = b) :
    cls c π 𝒥 PB (ρ.comp β₁) b =
      pullbackPicardHom (baseFibreMap c π ρ (RingHom.comp_assoc _ β₁ ρ).symm) (cls c π 𝒥 PB β₁ b₁) := by
  unfold cls
  rw [← pullbackPicardHom_comp_apply, clsMap_map c π 𝒥 β₁ ρ b₁ b hb]

theorem isPullback_baseFibreMap {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* M}
    (ρ : L →+* M) (h : ρ.comp ψ = ψ') :
    IsPullback (baseFibreMap c π ρ h) (baseFibreπ c π ψ') (baseFibreπ c π ψ)
      (Spec.map (CommRingCat.ofHom ρ)) := by
  refine IsPullback.of_right (h₁₂ := baseFibreι c π ψ) (v₁₃ := π)
    (h₂₂ := Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · rw [baseFibreMap_ι]
    have e2 : Spec.map (CommRingCat.ofHom ρ) ≫
        (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι) = Spec.map (CommRingCat.ofHom ψ') ≫ c.ι := by
      rw [← Category.assoc, ← Spec.map_comp, ← h]; rfl
    rw [e2]
    exact IsPullback.of_hasPullback _ _
  · rw [baseFibreMap_π]

/-- `Pic(T_L) → Pic(T_M)` is injective for a field extension `L ⊂ M` (`T → U` proper). -/
theorem injective_pullbackPicardHom_baseFibreMap [IsProper π]
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* M}
    (ρ : L →+* M) (h : ρ.comp ψ = ψ') :
    Function.Injective (pullbackPicardHom (baseFibreMap c π ρ h)) := by
  haveI hp : IsProper (baseFibreπ c π ψ) := inferInstanceAs (IsProper (pullback.snd _ _))
  have hP := isPullback_baseFibreMap c π ρ h
  have hg : baseFibreMap c π ρ h = hP.isoPullback.hom ≫
      pullback.fst (baseFibreπ c π ψ) (Spec.map (CommRingCat.ofHom ρ)) :=
    hP.isoPullback_hom_fst.symm
  rw [hg, pullbackPicardHom_comp]
  intro x y hxy
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hxy
  apply injective_pullbackPicardHom_fst ρ (baseFibreπ c π ψ)
  have key : ∀ z, pullbackPicardHom hP.isoPullback.inv (pullbackPicardHom hP.isoPullback.hom z) =
      z := fun z => by
    rw [← pullbackPicardHom_comp_apply, hP.isoPullback.inv_hom_id, pullbackPicardHom_id]; rfl
  have h1 := congrArg (pullbackPicardHom hP.isoPullback.inv) hxy
  rwa [key, key] at h1

/-- Pulling back along a field extension preserves degree `0` on the fibres of a smooth proper
curve family. -/
theorem pullback_mem_picDegZero [SmoothOfRelativeDimension 1 π] [IsProper π]
    {ψ : Localization.Away f →+* L} {ψ' : Localization.Away f →+* M} (ρ : L →+* M)
    (h : ρ.comp ψ = ψ') (x : (baseFibre c π ψ).picardGroup)
    (hx : x ∈ picDegZero (baseFibreπ c π ψ)) :
    pullbackPicardHom (baseFibreMap c π ρ h) x ∈ picDegZero (baseFibreπ c π ψ') := by
  have hdim := DegConst.topologicalKrullDim_fiber_le_one_of_smooth π
  haveI hp : IsProper (baseFibreπ c π ψ) := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hp' : IsProper (baseFibreπ c π ψ') := inferInstanceAs (IsProper (pullback.snd _ _))
  haveI hsm := DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ) ≫ c.ι)
  haveI hsm' := DegConst.smoothOfRelativeDimension_snd π (Spec.map (CommRingCat.ofHom ψ') ≫ c.ι)
  have hd : topologicalKrullDim (baseFibre c π ψ) ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π _) hsm
  have hd' : topologicalKrullDim (baseFibre c π ψ') ≤ 1 :=
    @DegConst.topologicalKrullDim_le_one_of_smooth _ _ _ (pullback.snd π _) hsm'
  letI : Algebra L M := ρ.toAlgebra
  have hP : IsPullback (baseFibreMap c π ρ h) (baseFibreπ c π ψ') (baseFibreπ c π ψ)
      (Spec.map (CommRingCat.ofHom (algebraMap L M))) := isPullback_baseFibreMap c π ρ h
  have e := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isPullback L M _ _ _ hP hd hd' x
  rw [picDegZero] at hx ⊢
  simp only [AddSubgroup.mem_iInf] at hx ⊢
  intro hp'' hd''
  rw [AddMonoidHom.mem_ker, DegConst.pullbackPicardHom_eq_schemePullbackClass]
  have := hx hp hd
  rw [AddMonoidHom.mem_ker] at this
  exact e.trans this

end KLOS.Neron.Spec.R2

end

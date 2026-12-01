module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Gen

set_option maxSynthPendingDepth 3

/-!
# L6: sections of the Poincaré family over a localization

For a localization `R₂ = B[1/b₀]` of `B` and a point `b ∈ 𝒥(R₂)` (over `A'`), `secMap` is the map
`T_{R₂} ⟶ T_B ×_B 𝒥_B`; for a field point `ρ : R₂ → M`, `secMap ∘ clsAux ρ = clsMap (ρ ∘ B → R₂)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {f : k[X]}
  (c : Chart p f) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj 𝒥]
  {B : Type u} [CommRing B] [Algebra (Localization.Away f) B] (b₀ : B)

/-- `T_{B[1/b₀]} ⟶ T_B`. -/
def relMapLoc :
    relFibre c π (algebraMap (Localization.Away f) (Localization.Away b₀)) ⟶
      relFibre c π (algebraMap (Localization.Away f) B) :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away b₀)))) (by
      rw [pullback.condition, Category.assoc]
      congr 1
      symm
      rw [← Category.assoc, ← Spec.map_comp]
      rfl)

/-- The section map `T_{B[1/b₀]} ⟶ T_B ×_B 𝒥_B` attached to a point `b ∈ 𝒥(B[1/b₀])`. -/
def secMapLoc (b : PtsAt 𝒥 (algebraMap (Localization.Away f) (Localization.Away b₀))) :
    relFibre c π (algebraMap (Localization.Away f) (Localization.Away b₀)) ⟶
      prodScheme c π 𝒥 B :=
  pullback.lift (relMapLoc c π b₀)
    (pullback.snd _ _ ≫ ((restrictPts 𝒥 (algebraMap B (Localization.Away b₀))).symm b).left) (by
      have hb := Over.w ((restrictPts 𝒥 (algebraMap B (Localization.Away b₀))).symm b)
      simp only [Over.mk_hom] at hb
      rw [Category.assoc, hb]
      exact pullback.lift_snd _ _ _)

theorem clsAux_comp_relMapLoc {M : Type u} [Field M] (ρ : Localization.Away b₀ →+* M) :
    clsAux c π ρ ≫ relMapLoc c π b₀ =
      clsAux c π (ρ.comp (algebraMap B (Localization.Away b₀))) := by
  apply pullback.hom_ext
  · rw [Category.assoc]
    have h1 : relMapLoc c π b₀ ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [h1]
    have h2 : clsAux c π ρ ≫ pullback.fst _ _ = baseFibreι c π
        (ρ.comp (algebraMap (Localization.Away f) (Localization.Away b₀))) := pullback.lift_fst _ _ _
    have h3 : clsAux c π (ρ.comp (algebraMap B (Localization.Away b₀))) ≫ pullback.fst _ _ =
        baseFibreι c π ((ρ.comp (algebraMap B (Localization.Away b₀))).comp
          (algebraMap (Localization.Away f) B)) := pullback.lift_fst _ _ _
    rw [h2, h3]; rfl
  · rw [Category.assoc]
    have h1 : relMapLoc c π b₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away b₀))) := pullback.lift_snd _ _ _
    rw [h1, ← Category.assoc]
    have h2 : clsAux c π ρ ≫ pullback.snd _ _ = baseFibreπ c π
        (ρ.comp (algebraMap (Localization.Away f) (Localization.Away b₀))) ≫
          Spec.map (CommRingCat.ofHom ρ) := pullback.lift_snd _ _ _
    have h3 : clsAux c π (ρ.comp (algebraMap B (Localization.Away b₀))) ≫ pullback.snd _ _ =
        baseFibreπ c π ((ρ.comp (algebraMap B (Localization.Away b₀))).comp
          (algebraMap (Localization.Away f) B)) ≫
          Spec.map (CommRingCat.ofHom (ρ.comp (algebraMap B (Localization.Away b₀)))) :=
      pullback.lift_snd _ _ _
    rw [h2, h3, Category.assoc, ← Spec.map_comp]
    rfl

theorem clsAux_comp_secMapLoc {M : Type u} [Field M] (ρ : Localization.Away b₀ →+* M)
    (b : PtsAt 𝒥 (algebraMap (Localization.Away f) (Localization.Away b₀))) :
    clsAux c π ρ ≫ secMapLoc c π 𝒥 b₀ b =
      clsMap c π 𝒥 (ρ.comp (algebraMap B (Localization.Away b₀)))
        (PtsAt.map 𝒥 ρ (by rfl) b) := by
  apply pullback.hom_ext
  · rw [Category.assoc]
    have h1 : secMapLoc c π 𝒥 b₀ b ≫ pullback.fst _ _ = relMapLoc c π b₀ := pullback.lift_fst _ _ _
    rw [h1, clsAux_comp_relMapLoc]
    unfold clsMap
    rw [pullback.lift_fst]
  · rw [Category.assoc]
    have h1 : secMapLoc c π 𝒥 b₀ b ≫ pullback.snd _ _ = pullback.snd _ _ ≫
        ((restrictPts 𝒥 (algebraMap B (Localization.Away b₀))).symm b).left := pullback.lift_snd _ _ _
    rw [h1, ← Category.assoc]
    unfold clsMap
    rw [pullback.lift_snd]
    have key : (restrictPts 𝒥 (ρ.comp (algebraMap B (Localization.Away b₀)))).symm
        (PtsAt.map 𝒥 ρ (by rfl) b) =
        PtsAt.map (restrictGrpObj B 𝒥) ρ rfl
          ((restrictPts 𝒥 (algebraMap B (Localization.Away b₀))).symm b) := by
      apply (restrictPts 𝒥 (ρ.comp (algebraMap B (Localization.Away b₀)))).injective
      rw [MulEquiv.apply_symm_apply,
        KLOS.MordellWeil.Weak.Spreading.restrictPts_map 𝒥 ρ rfl, MulEquiv.apply_symm_apply]
    rw [key]
    have h2 : clsAux c π ρ ≫ pullback.snd _ _ = baseFibreπ c π
        (ρ.comp (algebraMap (Localization.Away f) (Localization.Away b₀))) ≫
          Spec.map (CommRingCat.ofHom ρ) := pullback.lift_snd _ _ _
    rw [h2, Category.assoc]
    rfl

/-- The class `(sec_b)^*PB - x_R` on `T_{B[1/b₀]}`, restricted to a field point. -/
def NLoc (PB : (prodScheme c π 𝒥 B).picardGroup) (x : T.picardGroup)
    (b : PtsAt 𝒥 (algebraMap (Localization.Away f) (Localization.Away b₀))) :
    (relFibre c π (algebraMap (Localization.Away f) (Localization.Away b₀))).picardGroup :=
  pullbackPicardHom (secMapLoc c π 𝒥 b₀ b) PB - pullbackPicardHom (pullback.fst π _) x

theorem NLoc_restrict (PB : (prodScheme c π 𝒥 B).picardGroup) (x : T.picardGroup)
    (b : PtsAt 𝒥 (algebraMap (Localization.Away f) (Localization.Away b₀)))
    {M : Type u} [Field M] (ρ : Localization.Away b₀ →+* M) :
    pullbackPicardHom (clsAux c π ρ) (NLoc c π 𝒥 b₀ PB x b) =
      cls c π 𝒥 PB (ρ.comp (algebraMap B (Localization.Away b₀))) (PtsAt.map 𝒥 ρ (by rfl) b) -
        pullbackPicardHom (baseFibreι c π (ρ.comp (algebraMap (Localization.Away f)
          (Localization.Away b₀)))) x := by
  have e1 : pullbackPicardHom (clsAux c π ρ) (pullbackPicardHom (secMapLoc c π 𝒥 b₀ b) PB) =
      cls c π 𝒥 PB (ρ.comp (algebraMap B (Localization.Away b₀))) (PtsAt.map 𝒥 ρ (by rfl) b) := by
    refine (pullbackPicardHom_comp_apply (clsAux c π ρ) (secMapLoc c π 𝒥 b₀ b) PB).symm.trans ?_
    rw [clsAux_comp_secMapLoc c π 𝒥 b₀ ρ b]
    rfl
  have e2 : pullbackPicardHom (clsAux c π ρ) (pullbackPicardHom (pullback.fst π _) x) =
      pullbackPicardHom (baseFibreι c π (ρ.comp (algebraMap (Localization.Away f)
          (Localization.Away b₀)))) x := by
    refine (pullbackPicardHom_comp_apply (clsAux c π ρ) (pullback.fst π _) x).symm.trans ?_
    have : clsAux c π ρ ≫ pullback.fst π _ = baseFibreι c π (ρ.comp (algebraMap
        (Localization.Away f) (Localization.Away b₀))) := pullback.lift_fst _ _ _
    rw [this]
  unfold NLoc
  rw [map_sub, e1, e2]

end KLOS.Neron.Spec.R2.L6

end

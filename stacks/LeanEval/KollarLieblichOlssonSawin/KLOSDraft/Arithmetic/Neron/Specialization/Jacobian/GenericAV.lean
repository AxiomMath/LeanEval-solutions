module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.WeilGeneric
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.DescentAV

set_option maxSynthPendingDepth 3

/-!
# The generic fibre of an abelian scheme over a domain is an abelian variety
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Neron.Spec

section

variable {A' : Type u} [CommRing A'] [IsDomain A']

theorem specAlg_closedPoint :
    (specAlg A' (FractionRing A')) (IsLocalRing.closedPoint ↑(CommRingCat.of (FractionRing A'))) =
      genericPoint (Spec (CommRingCat.of A')) := by
  rw [genericPoint_eq_bot_of_affine]
  apply PrimeSpectrum.ext
  ext x
  simp only [specAlg, IsLocalRing.closedPoint]
  show x ∈ Ideal.comap (algebraMap A' (FractionRing A')) (IsLocalRing.maximalIdeal _) ↔ x ∈ (⊥ : Ideal A')
  rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, Ideal.mem_bot,
    map_eq_zero_iff _ (IsFractionRing.injective A' (FractionRing A'))]

/-- Two pullbacks of the same cospan have isomorphic integrality. -/
theorem isIntegral_of_isPullback_eq {X Y Z P₁ P₂ : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {a₁ : P₁ ⟶ X} {b₁ : P₁ ⟶ Y} {a₂ : P₂ ⟶ X} {b₂ : P₂ ⟶ Y}
    (h₁ : IsPullback a₁ b₁ f g) (h₂ : IsPullback a₂ b₂ f g) [IsIntegral P₁] : IsIntegral P₂ :=
  IsIntegral.of_isIso (h₁.isoIsPullback _ _ h₂).hom

variable (𝒥 : Over (Spec (CommRingCat.of A'))) [GrpObj 𝒥] [IsAbelianScheme 𝒥]

theorem geometricallyIntegral_generic :
    GeometricallyIntegral (restrictGrpObj (FractionRing A') 𝒥).hom := by
  obtain ⟨ρ, hρ⟩ := exists_factor_residueField (FractionRing A') (specAlg A' (FractionRing A'))
    (genericPoint (Spec (CommRingCat.of A'))) specAlg_closedPoint
  have hF := IsAbelianScheme.fibre_isAbelianVariety (G := 𝒥) (genericPoint (Spec (CommRingCat.of A')))
  rw [geometricallyIntegral_iff_isIntegral_pullback]
  intro K' _ _
  letI : Algebra ((Spec (CommRingCat.of A')).residueField (genericPoint (Spec (CommRingCat.of A'))))
      K' := ((algebraMap (FractionRing A') K').comp ρ.hom).toAlgebra
  have h1 := (geometricallyIntegral_iff_isIntegral_pullback _).1 hF.toGeometricallyIntegral K'
  let g₁ := (Spec (CommRingCat.of A')).fromSpecResidueField (genericPoint (Spec (CommRingCat.of A')))
  let g₂ := specAlg A' (FractionRing A')
  let u₁ := Spec.map (CommRingCat.ofHom (algebraMap
    ((Spec (CommRingCat.of A')).residueField (genericPoint (Spec (CommRingCat.of A')))) K'))
  let u₂ := Spec.map (CommRingCat.ofHom (algebraMap (FractionRing A') K'))
  have hu : u₁ ≫ g₁ = u₂ ≫ g₂ := by
    show u₁ ≫ g₁ = u₂ ≫ (specAlg A' (FractionRing A'))
    rw [hρ, ← Category.assoc]
    congr 1
    exact Spec.map_comp ρ (CommRingCat.ofHom (algebraMap (FractionRing A') K'))
  have s₁ : IsPullback (pullback.fst (pullback.snd 𝒥.hom g₁) u₁ ≫ pullback.fst 𝒥.hom g₁)
      (pullback.snd (pullback.snd 𝒥.hom g₁) u₁) 𝒥.hom (u₁ ≫ g₁) :=
    (IsPullback.of_hasPullback (pullback.snd 𝒥.hom g₁) u₁).paste_horiz
      (IsPullback.of_hasPullback 𝒥.hom g₁)
  have s₂ : IsPullback (pullback.fst (pullback.snd 𝒥.hom g₂) u₂ ≫ pullback.fst 𝒥.hom g₂)
      (pullback.snd (pullback.snd 𝒥.hom g₂) u₂) 𝒥.hom (u₂ ≫ g₂) :=
    (IsPullback.of_hasPullback (pullback.snd 𝒥.hom g₂) u₂).paste_horiz
      (IsPullback.of_hasPullback 𝒥.hom g₂)
  rw [← hu] at s₂
  haveI : IsIntegral (pullback (pullback.snd 𝒥.hom g₁) u₁) := h1
  exact isIntegral_of_isPullback_eq s₁ s₂

/-- The generic fibre of an abelian scheme over a domain is an abelian variety. -/
theorem isAbelianVariety_generic' :
    IsAbelianVariety (FractionRing A') (restrictGrpObj (FractionRing A') 𝒥) := by
  have hgi := geometricallyIntegral_generic 𝒥
  haveI hP0 : IsProper 𝒥.hom := inferInstance
  haveI hP1 : LocallyOfFinitePresentation 𝒥.hom := inferInstance
  have hp : (restrictGrpObj (FractionRing A') 𝒥).hom = pullback.snd 𝒥.hom (specAlg A' (FractionRing A')) :=
    rfl
  have h1 : IsProper (pullback.snd 𝒥.hom (specAlg A' (FractionRing A'))) := inferInstance
  have h2 : IsSeparated (pullback.snd 𝒥.hom (specAlg A' (FractionRing A'))) := inferInstance
  have h3 : LocallyOfFiniteType (pullback.snd 𝒥.hom (specAlg A' (FractionRing A'))) :=
    inferInstance
  have h4 : QuasiCompact (pullback.snd 𝒥.hom (specAlg A' (FractionRing A'))) := inferInstance
  have h1' : IsProper (restrictGrpObj (FractionRing A') 𝒥).hom := h1
  have h2' : IsSeparated (restrictGrpObj (FractionRing A') 𝒥).hom := h2
  have h3' : LocallyOfFiniteType (restrictGrpObj (FractionRing A') 𝒥).hom := h3
  have h4' : QuasiCompact (restrictGrpObj (FractionRing A') 𝒥).hom := h4
  have h5' : UniversallyClosed (restrictGrpObj (FractionRing A') 𝒥).hom := inferInstance
  have hint : IsIntegral (restrictGrpObj (FractionRing A') 𝒥).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (restrictGrpObj (FractionRing A') 𝒥).hom
  exact @IsAbelianVariety.mk (FractionRing A') _ (restrictGrpObj (FractionRing A') 𝒥) _
    (@IsProperVariety.mk (FractionRing A') _ _ _
      (@IsVariety.mk (FractionRing A') _ _ _ hint _ _ _) _) hgi

end

end KLOS.Neron.Spec

end

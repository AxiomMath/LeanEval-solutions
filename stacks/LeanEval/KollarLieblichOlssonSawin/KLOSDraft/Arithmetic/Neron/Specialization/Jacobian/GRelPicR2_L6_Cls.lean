module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelPicR2Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.GRelAJModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2_L6_Descent

set_option maxSynthPendingDepth 3

/-!
# Leaf L6: naturality of the classifying maps `cls_β` in the field point `β`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial Stacks.SheafOfModules

universe u

namespace KLOS.Neron.Spec.G.R2.L6

open KLOS.MordellWeil.Weak.Spreading (restrictGrpObj restrictPts specAlg)

variable {k : Type u} [Field k] {U T : Scheme.{u}} {p : U ⟶ Spec (CommRingCat.of k)} {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]
  (c : Chart p Ab) (π : T ⟶ U) (𝒥 : Over (Spec (CommRingCat.of (Ab)))) [GrpObj 𝒥]
  {R : Type u} [CommRing R] [Algebra (Ab) R] {M M' : Type u} [Field M] [Field M']

theorem comp_alg_eq (β : R →+* M) (β' : R →+* M') (κ : M →+* M') (hκ : κ.comp β = β') :
    κ.comp (β.comp (algebraMap (Ab) R)) =
      β'.comp (algebraMap (Ab) R) := by
  rw [← hκ]; rfl

theorem clsAux_map (β : R →+* M) (β' : R →+* M') (κ : M →+* M') (hκ : κ.comp β = β') :
    clsAux c π β' = baseFibreMap c π κ (comp_alg_eq β β' κ hκ) ≫ clsAux c π β := by
  apply pullback.hom_ext
  · simp only [clsAux, pullback.lift_fst, Category.assoc]
    exact (baseFibreMap_ι c π κ (comp_alg_eq β β' κ hκ)).symm
  · simp only [clsAux, pullback.lift_snd, Category.assoc, baseFibreMap_π_assoc]
    rw [← Spec.map_comp]
    subst hκ
    rfl

theorem clsMap_map (β : R →+* M) (β' : R →+* M') (κ : M →+* M') (hκ : κ.comp β = β')
    (b : PtsAt 𝒥 (β.comp (algebraMap (Ab) R))) :
    clsMap c π 𝒥 β' (PtsAt.map 𝒥 κ (comp_alg_eq β β' κ hκ) b) =
      baseFibreMap c π κ (comp_alg_eq β β' κ hκ) ≫ clsMap c π 𝒥 β b := by
  apply pullback.hom_ext
  · simp only [clsMap, pullback.lift_fst, Category.assoc, clsAux_map c π β β' κ hκ]
  · simp only [clsMap, pullback.lift_snd, Category.assoc, baseFibreMap_π_assoc]
    have key : (restrictPts 𝒥 β').symm (PtsAt.map 𝒥 κ (comp_alg_eq β β' κ hκ) b) =
        PtsAt.map (restrictGrpObj R 𝒥) κ hκ ((restrictPts 𝒥 β).symm b) := by
      apply (restrictPts 𝒥 β').injective
      rw [MulEquiv.apply_symm_apply,
        KLOS.MordellWeil.Weak.Spreading.restrictPts_map 𝒥 κ hκ, MulEquiv.apply_symm_apply]
    rw [key]
    rfl

/-- **Naturality of the classifying map in the field point.** -/
theorem cls_map (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* M) (β' : R →+* M')
    (κ : M →+* M') (hκ : κ.comp β = β')
    (b : PtsAt 𝒥 (β.comp (algebraMap (Ab) R))) :
    cls c π 𝒥 PB β' (PtsAt.map 𝒥 κ (comp_alg_eq β β' κ hκ) b) =
      pullbackPicardHom (baseFibreMap c π κ (comp_alg_eq β β' κ hκ)) (cls c π 𝒥 PB β b) := by
  unfold cls
  rw [clsMap_map c π 𝒥 β β' κ hκ b, pullbackPicardHom_comp_apply]

theorem clsFor_map (PB : (prodScheme c π 𝒥 R).picardGroup) (β : R →+* M) (β' : R →+* M')
    (κ : M →+* M') (hκ : κ.comp β = β') {ψ₁ : Ab →+* M}
    {ψ₁' : Ab →+* M'} (hβ : β.comp (algebraMap (Ab) R) = ψ₁)
    (hβ' : β'.comp (algebraMap (Ab) R) = ψ₁') (hψ : κ.comp ψ₁ = ψ₁')
    (b : PtsAt 𝒥 ψ₁) :
    clsFor c π 𝒥 PB β' ψ₁' hβ' (PtsAt.map 𝒥 κ hψ b) =
      pullbackPicardHom (baseFibreMap c π κ hψ) (clsFor c π 𝒥 PB β ψ₁ hβ b) := by
  subst hβ hβ'
  exact cls_map c π 𝒥 PB β β' κ hκ b

/-- `GoodAt`, transported to a structure map `ψ₁` equal to `β ∘ ψ₀`. -/
theorem goodAtFor {PB : (prodScheme c π 𝒥 R).picardGroup} {β : R →+* M}
    {ψ₁ : Ab →+* M} (hβ : β.comp (algebraMap (Ab) R) = ψ₁)
    (hg : GoodAt c π 𝒥 PB β) :
    (∀ b, clsFor c π 𝒥 PB β ψ₁ hβ b ∈ picDegZero (baseFibreπ c π ψ₁)) ∧
    (∀ b b', clsFor c π 𝒥 PB β ψ₁ hβ (b * b') =
      clsFor c π 𝒥 PB β ψ₁ hβ b + clsFor c π 𝒥 PB β ψ₁ hβ b') ∧
    Function.Injective (clsFor c π 𝒥 PB β ψ₁ hβ) ∧
    ∀ x ∈ picDegZero (baseFibreπ c π ψ₁), ∃ b, clsFor c π 𝒥 PB β ψ₁ hβ b = x := by
  subst hβ
  exact hg

/-- For a good field point the classifying map is a group isomorphism `𝒥(ψ₁) ≃ Pic⁰(T_{ψ₁})`. -/
def clsEquiv {PB : (prodScheme c π 𝒥 R).picardGroup} {β : R →+* M}
    {ψ₁ : Ab →+* M} (hβ : β.comp (algebraMap (Ab) R) = ψ₁)
    (hg : GoodAt c π 𝒥 PB β) :
    PtsAt 𝒥 ψ₁ ≃* Multiplicative (picDegZero (baseFibreπ c π ψ₁)) :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun b => Multiplicative.ofAdd ⟨clsFor c π 𝒥 PB β ψ₁ hβ b,
      (goodAtFor c π 𝒥 hβ hg).1 b⟩) (fun b b' => by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact (goodAtFor c π 𝒥 hβ hg).2.1 b b'))
    ⟨fun b b' hbb => (goodAtFor c π 𝒥 hβ hg).2.2.1 (congrArg (fun z => (Multiplicative.toAdd z).1) hbb),
      fun z => by
        obtain ⟨b, hb⟩ := (goodAtFor c π 𝒥 hβ hg).2.2.2 _ (Multiplicative.toAdd z).2
        exact ⟨b, Multiplicative.toAdd.injective (Subtype.ext hb)⟩⟩

theorem clsEquiv_val {PB : (prodScheme c π 𝒥 R).picardGroup} {β : R →+* M}
    {ψ₁ : Ab →+* M} (hβ : β.comp (algebraMap (Ab) R) = ψ₁)
    (hg : GoodAt c π 𝒥 PB β) (b : PtsAt 𝒥 ψ₁) :
    (Multiplicative.toAdd (clsEquiv c π 𝒥 hβ hg b)).1 = clsFor c π 𝒥 PB β ψ₁ hβ b := rfl

end KLOS.Neron.Spec.G.R2.L6

end

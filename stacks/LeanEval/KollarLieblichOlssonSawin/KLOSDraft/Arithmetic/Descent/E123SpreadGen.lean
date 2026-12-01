module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadModel
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYonedaAux1

set_option maxSynthPendingDepth 3

/-!
# The generic natural family of point homomorphisms attached to `τ'` and the model `φ`

(auxiliary for `exists_pair_data`; see `blueprint/B-descent-E123glue.md`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak
  KLOS.MordellWeil.Weak.Spreading

universe u

namespace KLOS.Descent.E123

section Gen

variable {Fb K K' R₀ Λ : Type u} [Field Fb] [Field K] [Field K'] [Algebra Fb K'] [Algebra K K']
  [CommRing R₀] [Algebra R₀ K] [CommRing Λ]
  (B' : Over (Spec (CommRingCat.of Fb))) [GrpObj B']
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
  (𝒜₀ : Over (Spec (CommRingCat.of R₀))) [GrpObj 𝒜₀]
  (τ' : BbcG (algebraMap Fb K') B' ⟶ BbcG (algebraMap K K') A)
  (φ : restrictGrpObj K 𝒜₀ ⟶ A) [IsIso φ] [IsMonHom φ]
  (incL : Fb →+* Λ) (incR : R₀ →+* Λ) (l : Λ →+* K')
  (hL : l.comp incL = algebraMap Fb K')
  (hR : l.comp incR = (algebraMap K K').comp (algebraMap R₀ K))

/-- The `K'`-algebra-point homomorphism `B'_Λ(θ∘l) → 𝒜₀_Λ(θ∘l)` induced by `τ'` and `φ`. -/
def genFam [IsMonHom τ'] {T : Type u} [CommRing T] (θ : K' →+* T) :
    PtsAt (BbcG incL B') (θ.comp l) →* PtsAt (BbcG incR 𝒜₀) (θ.comp l) :=
  MonoidHom.mk'
    (fun x => pullLift incR 𝒜₀ (θ.comp l)
      (by rw [RingHom.comp_assoc, hR, ← RingHom.comp_assoc])
      ((modelPts0 𝒜₀ A φ (θ.comp (algebraMap K K'))).symm
        (pullProj (algebraMap K K') A θ rfl
          (pullLift (algebraMap Fb K') B' θ rfl
            (pullProj incL B' (θ.comp l) (by rw [RingHom.comp_assoc, hL]) x) ≫ τ'))))
    (by
      intro x y
      have hm : ∀ z z' : PtsAt (BbcG (algebraMap Fb K') B') θ,
          (z * z') ≫ τ' = (z ≫ τ') * (z' ≫ τ') := fun z z' => by
            rw [Hom.mul_def, Hom.mul_def, Category.assoc, IsMonHom.mul_hom, ← Category.assoc,
              CartesianMonoidalCategory.lift_map]
      simp only [pullProj_mul, pullLift_mul, hm, map_mul])

include hL hR in
theorem genFam_nat [IsMonHom τ'] {T T' : Type u} [CommRing T] [CommRing T'] (θ : K' →+* T)
    (ρ : T →+* T') (θ' : K' →+* T') (h : ρ.comp θ = θ')
    (x : PtsAt (BbcG incL B') (θ.comp l)) :
    genFam B' A 𝒜₀ τ' φ incL incR l hL hR θ'
        (PtsAt.map (BbcG incL B') ρ (ringHom_comp_comp_eq _ h) x) =
      PtsAt.map (BbcG incR 𝒜₀) ρ (ringHom_comp_comp_eq _ h)
        (genFam B' A 𝒜₀ τ' φ incL incR l hL hR θ x) := by
  have hρ : ρ.comp (θ.comp l) = θ'.comp l := by rw [← h, RingHom.comp_assoc]
  have hρK : ρ.comp (θ.comp (algebraMap K K')) = θ'.comp (algebraMap K K') := by
    rw [← h, RingHom.comp_assoc]
  have hρFb : ρ.comp (θ.comp (algebraMap Fb K')) = θ'.comp (algebraMap Fb K') := by
    rw [← h, RingHom.comp_assoc]
  have hsymm : ∀ y : PtsAt A (θ.comp (algebraMap K K')),
      (modelPts0 𝒜₀ A φ (θ'.comp (algebraMap K K'))).symm (PtsAt.map A ρ hρK y) =
        PtsAt.map 𝒜₀ ρ (by rw [← RingHom.comp_assoc, hρK]) ((modelPts0 𝒜₀ A φ (θ.comp (algebraMap K K'))).symm y) := by
    intro y
    apply (modelPts0 𝒜₀ A φ (θ'.comp (algebraMap K K'))).injective
    rw [MulEquiv.apply_symm_apply, modelPts0_map 𝒜₀ A φ (θ.comp (algebraMap K K')) ρ _ hρK,
      MulEquiv.apply_symm_apply]
  have hcomp : ∀ z : PtsAt (BbcG (algebraMap Fb K') B') θ,
      PtsAt.map (BbcG (algebraMap Fb K') B') ρ h z ≫ τ' =
        PtsAt.map (BbcG (algebraMap K K') A) ρ h (z ≫ τ') := by
    intro z
    simp only [PtsAt.map, MonoidHom.coe_mk, OneHom.coe_mk, Category.assoc]
  simp only [genFam, MonoidHom.mk'_apply]
  rw [pullProj_map incL B' (θ.comp l) _ ρ (θ'.comp l) hρ _ _ hρFb x,
    pullLift_map (algebraMap Fb K') B' θ rfl ρ θ' h _ rfl hρFb, hcomp,
    pullProj_map (algebraMap K K') A θ rfl ρ θ' h _ rfl hρK, hsymm,
    pullLift_map incR 𝒜₀ (θ.comp l) _ ρ (θ'.comp l) hρ _ _ _]

end Gen

end KLOS.Descent.E123

end

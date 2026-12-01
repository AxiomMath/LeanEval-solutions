module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadHomLimit
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadPairProofAux1

set_option maxSynthPendingDepth 3

/-!
# (S3 core) pointwise formulas for `X ×_{k₁₀} Spec (K ⊗ S)` and the construction of `σ₂`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable (k₀ : Type u) [Field k₀] (S : Type u) [CommRing S] [Algebra k₀ S]
  {k₁₀ : Type u} [Field k₁₀] (B₀ : Over (Spec (CommRingCat.of k₁₀))) [GrpObj B₀]
  {K' : Type u} [Field K'] [Algebra k₀ K']

/-- `(B₀ ×_{k₁₀} K') ×_{K'} Spec (K' ⊗ S) ≅ B₀ ×_{k₁₀} Spec (K' ⊗ S)`. -/
def Niso (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ) :
    (Bbc k₀ K' S (BbcG φ B₀)).left ≅ pullback B₀.hom (Spec.map (CommRingCat.ofHom r)) :=
  pullbackLeftPullbackSndIso B₀.hom (Spec.map (CommRingCat.ofHom φ))
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)))) ≪≫
    pullback.congrHom rfl (by rw [← Spec.map_comp]; subst hr; rfl)

theorem congrHom_fst {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂)
    [HasPullback f g₁] [HasPullback f g₂] :
    (pullback.congrHom (rfl : f = f) h).hom ≫ pullback.fst f g₂ = pullback.fst f g₁ := by
  subst h; simp

theorem congrHom_snd {X Y Z : Scheme.{u}} {f : X ⟶ Z} {g₁ g₂ : Y ⟶ Z} (h : g₁ = g₂)
    [HasPullback f g₁] [HasPullback f g₂] :
    (pullback.congrHom (rfl : f = f) h).hom ≫ pullback.snd f g₂ = pullback.snd f g₁ := by
  subst h; simp

variable {B₀ k₀ S}

theorem Niso_hom_fst (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ) :
    (Niso k₀ S B₀ φ r hr).hom ≫ pullback.fst B₀.hom _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
  unfold Niso
  rw [Iso.trans_hom, Category.assoc, congrHom_fst, pullbackLeftPullbackSndIso_hom_fst]
  rfl

theorem Niso_hom_snd (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ) :
    (Niso k₀ S B₀ φ r hr).hom ≫ pullback.snd B₀.hom _ = (Bbc k₀ K' S (BbcG φ B₀)).hom := by
  unfold Niso
  rw [Iso.trans_hom, Category.assoc, congrHom_snd, pullbackLeftPullbackSndIso_hom_snd]
  rfl

variable (J : Over (Spec (CommRingCat.of S))) [GrpObj J]

theorem evalSch_left (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ)
    (σ : Bbc k₀ K' S (BbcG φ B₀) ⟶ Jbc k₀ K' S J) {R : Type u} [CommRing R]
    (θ : K' →+* R) (ψ : S →+* R) (h : θ.comp (algebraMap k₀ K') = ψ.comp (algebraMap k₀ S))
    (x : PtsAt B₀ (θ.comp φ)) :
    (evalSch k₀ K' S J (BbcG φ B₀) σ θ ψ h (pullLift φ B₀ θ rfl x)).left =
      pullback.lift x.left (Spec.map (CommRingCat.ofHom (tensLift k₀ K' S θ ψ h)))
        (by
          have h1 : x.left ≫ B₀.hom = Spec.map (CommRingCat.ofHom (θ.comp φ)) := Over.w x
          have e : (tensLift k₀ K' S θ ψ h).comp
              ((Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ) =
              θ.comp φ := by rw [← RingHom.comp_assoc, tensLift_left]
          rw [h1, ← Spec.map_comp, hr]
          exact congrArg (fun m => Spec.map (CommRingCat.ofHom m)) e.symm) ≫
        (Niso k₀ S B₀ φ r hr).inv ≫ σ.left ≫ pullback.fst _ _ := by
  have hz : (pullLift (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S))
      (BbcG φ B₀) (tensLift k₀ K' S θ ψ h) (tensLift_left k₀ K' S θ ψ h)
      (pullLift φ B₀ θ rfl x)).left =
      pullback.lift x.left (Spec.map (CommRingCat.ofHom (tensLift k₀ K' S θ ψ h)))
        (by
          have h1 : x.left ≫ B₀.hom = Spec.map (CommRingCat.ofHom (θ.comp φ)) := Over.w x
          have e : (tensLift k₀ K' S θ ψ h).comp
              ((Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ) =
              θ.comp φ := by rw [← RingHom.comp_assoc, tensLift_left]
          rw [h1, ← Spec.map_comp, hr]
          exact congrArg (fun m => Spec.map (CommRingCat.ofHom m)) e.symm) ≫
        (Niso k₀ S B₀ φ r hr).inv := by
    rw [Iso.eq_comp_inv]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Niso_hom_fst, pullback.lift_fst]
      simp only [pullLift, Over.homMk_left, pullback.lift_fst_assoc, pullback.lift_fst]
    · rw [Category.assoc, Niso_hom_snd, pullback.lift_snd]
      exact Over.w _
  unfold evalSch evalOmega pullProj
  simp only [Over.homMk_left, Over.comp_left]
  rw [hz]
  simp only [Category.assoc]

/-- the morphism `N ⟶ J_{K'⊗S}` attached to `g : B₀ ×_{k₁₀} Spec (K' ⊗ S) ⟶ J`. -/
def sigmaOf (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ)
    (g : pullback B₀.hom (Spec.map (CommRingCat.ofHom r)) ⟶ J.left)
    (hg : g ≫ J.hom = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k₀) (A := K') (B := S)).toRingHom)) :
    Bbc k₀ K' S (BbcG φ B₀) ⟶ Jbc k₀ K' S J :=
  Over.homMk (pullback.lift ((Niso k₀ S B₀ φ r hr).hom ≫ g) (Bbc k₀ K' S (BbcG φ B₀)).hom (by
    rw [Category.assoc, hg, ← Category.assoc, Niso_hom_snd]))
    (pullback.lift_snd _ _ _)

theorem sigmaOf_left_fst (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ)
    (g : pullback B₀.hom (Spec.map (CommRingCat.ofHom r)) ⟶ J.left)
    (hg : g ≫ J.hom = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k₀) (A := K') (B := S)).toRingHom)) :
    (sigmaOf J φ r hr g hg).left ≫ pullback.fst _ _ = (Niso k₀ S B₀ φ r hr).hom ≫ g := by
  simp only [sigmaOf, Over.homMk_left, pullback.lift_fst]

theorem evalSch_sigmaOf_left (φ : k₁₀ →+* K') (r : k₁₀ →+* K' ⊗[k₀] S)
    (hr : r = (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ)
    (g : pullback B₀.hom (Spec.map (CommRingCat.ofHom r)) ⟶ J.left)
    (hg : g ≫ J.hom = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := k₀) (A := K') (B := S)).toRingHom))
    {R : Type u} [CommRing R]
    (θ : K' →+* R) (ψ : S →+* R) (h : θ.comp (algebraMap k₀ K') = ψ.comp (algebraMap k₀ S))
    (x : PtsAt B₀ (θ.comp φ)) :
    (evalSch k₀ K' S J (BbcG φ B₀) (sigmaOf J φ r hr g hg) θ ψ h (pullLift φ B₀ θ rfl x)).left =
      pullback.lift x.left (Spec.map (CommRingCat.ofHom (tensLift k₀ K' S θ ψ h)))
        (by
          have h1 : x.left ≫ B₀.hom = Spec.map (CommRingCat.ofHom (θ.comp φ)) := Over.w x
          have e : (tensLift k₀ K' S θ ψ h).comp
              ((Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := K') (B := S)).comp φ) =
              θ.comp φ := by rw [← RingHom.comp_assoc, tensLift_left]
          rw [h1, ← Spec.map_comp, hr]
          exact congrArg (fun m => Spec.map (CommRingCat.ofHom m)) e.symm) ≫ g := by
  rw [evalSch_left J φ r hr, sigmaOf_left_fst]
  simp

end KLOS.Descent

end

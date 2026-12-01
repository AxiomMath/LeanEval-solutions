module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceSpreadYoneda

set_option maxSynthPendingDepth 3

/-!
# (S3) auxiliary: precomposition with a group homomorphism `f : A ⟶ A'` on points and on `evalSch`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct
open KLOS.Neron.Spec

universe u

namespace KLOS.Descent

section Pull

variable {K T R : Type u} [CommRing K] [CommRing T] [CommRing R] (i : K →+* T)
  {A A' : Over (Spec (CommRingCat.of K))} [GrpObj A] [GrpObj A']

theorem pullLift_comp (f : A ⟶ A') (ω : T →+* R) {θ : K →+* R} (hθ : ω.comp i = θ)
    (x : PtsAt A θ) :
    pullLift i A' ω hθ (x ≫ f) =
      pullLift i A ω hθ x ≫ (Over.pullback (Spec.map (CommRingCat.ofHom i))).map f := by
  have e1 : ((Over.pullback (Spec.map (CommRingCat.ofHom i))).map f).left ≫
      pullback.fst A'.hom (Spec.map (CommRingCat.ofHom i)) =
      pullback.fst A.hom (Spec.map (CommRingCat.ofHom i)) ≫ f.left :=
    pullback.lift_fst _ _ _
  have e2 : ((Over.pullback (Spec.map (CommRingCat.ofHom i))).map f).left ≫
      pullback.snd A'.hom (Spec.map (CommRingCat.ofHom i)) =
      pullback.snd A.hom (Spec.map (CommRingCat.ofHom i)) :=
    pullback.lift_snd _ _ _
  apply Over.OverMorphism.ext
  refine pullback.hom_ext ?_ ?_
  · simp only [pullLift, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst_assoc,
      e1, pullback.lift_fst]
  · simp only [pullLift, Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd, e2]

end Pull

variable (k₀ : Type u) [Field k₀] (L : Type u) [Field L] [Algebra k₀ L] (S : Type u) [CommRing S]
  [Algebra k₀ S] (J : Over (Spec (CommRingCat.of S))) [GrpObj J]

/-- Base change of a group-object morphism is a group-object morphism. -/
theorem isMonHom_bbc_map {A A' : Over (Spec (CommRingCat.of L))} [GrpObj A] [GrpObj A']
    (f : A ⟶ A') [IsMonHom f] :
    IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := L) (B := S))))).map f) :=
  inferInstanceAs (IsMonHom ((Over.pullback (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := L) (B := S))))).mapGrp.map
          (Grp.ofHom f)).hom.hom)

theorem evalSch_precomp {A A' : Over (Spec (CommRingCat.of L))} [GrpObj A] [GrpObj A']
    (f : A ⟶ A') (σ : Bbc k₀ L S A' ⟶ Jbc k₀ L S J) {R : Type u} [CommRing R]
    (θ : L →+* R) (ψ : S →+* R) (h : θ.comp (algebraMap k₀ L) = ψ.comp (algebraMap k₀ S))
    (y : PtsAt A θ) :
    evalSch k₀ L S J A
      ((Over.pullback (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := k₀) (A := L) (B := S))))).map f ≫ σ)
      θ ψ h y = evalSch k₀ L S J A' σ θ ψ h (y ≫ f) := by
  unfold evalSch evalOmega
  rw [pullLift_comp, Category.assoc]

end KLOS.Descent

end

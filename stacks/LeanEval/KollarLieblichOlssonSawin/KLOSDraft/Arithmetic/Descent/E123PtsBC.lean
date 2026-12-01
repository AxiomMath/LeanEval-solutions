module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Conc

set_option maxSynthPendingDepth 3

/-!
# `A_{K'}(K') ≃ A(K')` (adjunction `Over.map ⊣ Over.pullback`)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

variable {K : Type u} [Field K] (K' : Type u) [Field K'] [Algebra K K']
  (A : Over (Spec (CommRingCat.of K))) [GrpObj A]

theorem liftPt_bijective :
    Function.Bijective (liftPt (k := K) (A := K') (A' := K') (X := A)) := by
  unfold liftPt
  have hiso : IsIso (prHom (k := K) (A := K') K') := by
    refine ⟨Over.homMk (𝟙 _) ?_, ?_, ?_⟩
    · simp only [Over.mk_hom, Over.map_obj_hom, specStruct]
      rw [spec_algebraMap_self]; simp
    · ext; simp [prHom]
    · ext; simp [prHom]
  have h1 : Function.Bijective (fun a : (Over.mk (specStruct K K') : Over (Spec (CommRingCat.of K))) ⟶ A =>
      prHom (k := K) (A := K') K' ≫ a) := by
    constructor
    · intro a b h; exact (cancel_epi _).1 h
    · intro b; exact ⟨inv (prHom (k := K) (A := K') K') ≫ b, by simp⟩
  exact ((Over.mapPullbackAdj (specStruct K K')).homEquiv _ _).bijective.comp h1

/-- `A(K') ≃ A_{K'}(K')`. -/
def ptsBaseChange :
    Pts ((baseChangeFun K K').obj A) K' ≃+ Pts A K' :=
  MulEquiv.toAdditive
    (MulEquiv.ofBijective (MonoidHom.mk' (liftPt (k := K) (A := K') (A' := K') (X := A))
      liftPt_mul) (liftPt_bijective K' A)).symm

end KLOS.Descent.E123

end

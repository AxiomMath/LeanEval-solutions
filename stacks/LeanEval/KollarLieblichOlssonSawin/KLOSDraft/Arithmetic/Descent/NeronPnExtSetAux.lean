module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.KernelZero
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Basic

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Base change of `j : U ⟶ ℙᵐ_k` to `ℙᵐ_K`, auxiliary construction
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {m : ℕ}

/-- The structure map of `ℙᵐ_K` factors the lift. -/
def jLift {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    bcK K (j ≫ Pn.toSpec k m) ⟶ projectiveSpaceOver m (Spec (.of K)) :=
  (isPullback_projectiveSpaceOverMap m (specExt k K)).lift
    (pullback.fst _ _ ≫ j ≫ (pnIso k m).hom) (pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc]
      erw [pnIso_hom_fst]
      exact pullback.condition)

@[reassoc]
theorem jLift_fst {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    jLift K j ≫ projectiveSpaceOverMap m (specExt k K) =
      pullback.fst _ _ ≫ j ≫ (pnIso k m).hom :=
  (isPullback_projectiveSpaceOverMap m (specExt k K)).lift_fst _ _ _

@[reassoc]
theorem jLift_snd {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    jLift K j ≫ projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K) = pullback.snd _ _ :=
  (isPullback_projectiveSpaceOverMap m (specExt k K)).lift_snd _ _ _

theorem isPullback_jLift {U : Scheme.{u}} (j : U ⟶ Pn k m) :
    IsPullback (jLift K j) (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K))
      (projectiveSpaceOverMap m (specExt k K)) (j ≫ (pnIso k m).hom) := by
  have outer : IsPullback (jLift K j ≫ projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K))
      (pullback.fst (j ≫ Pn.toSpec k m) (specExt k K)) (specExt k K)
      ((j ≫ (pnIso k m).hom) ≫ projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) := by
    rw [jLift_snd, Category.assoc]
    erw [pnIso_hom_fst]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right outer (jLift_fst K j)
    (isPullback_projectiveSpaceOverMap m (specExt k K)).flip

end KLOS.Descent.PnExt

end

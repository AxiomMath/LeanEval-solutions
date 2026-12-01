module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Over
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.ExternalTensorProduct

set_option maxSynthPendingDepth 3

/-!
# C-c.1: `m^*N ≅ p₁^*N ⊗ p₂^*N` for translation invariant `N`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open RingedSpaceModuleAdjunction

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

theorem sepB {B : Ob L} [GrpObj B] [IsAbelianVariety L B] : Scheme.IsSeparated B.left := by
  have : IsSeparated B.hom := inferInstance
  have : IsSeparated (terminal.from (Spec (CommRingCat.of L))) := inferInstance
  refine ⟨?_⟩
  rw [show terminal.from B.left = B.hom ≫ terminal.from _ from Subsingleton.elim _ _]
  infer_instance

theorem nonempty_pullback_mul_iso [IsAlgClosed L] (B : Ob L) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety L B] (N : LineBundle B)
    (hN : ∀ x : 𝟙_ (Ob L) ⟶ B, N.pbClass (translation B x) = N.cls) :
    Nonempty ((Scheme.Modules.pullback (μ[B]).left).obj N.M ≅
      externalTensorProduct B.hom B.hom N.M N.M) := by
  have h := LineBundle.pbClass_mul_of_translation_aux B N hN
  haveI := N.inv
  have hA := Stacks.RingedSpace.modulePullback_isInvertible (μ[B]).left.toLRSHom.toShHom N.M
  have h1 := Stacks.RingedSpace.modulePullback_isInvertible
    (CartesianMonoidalCategory.fst B B).left.toLRSHom.toShHom N.M
  have h2 := Stacks.RingedSpace.modulePullback_isInvertible
    (CartesianMonoidalCategory.snd B B).left.toLRSHom.toShHom N.M
  have hT := Stacks.SheafOfModules.tensorProduct_isInvertible (B ⊗ B).left.presheaf
    (B ⊗ B).left.ringCatIsSheaf ((modulePullback (CartesianMonoidalCategory.fst B B).left.toLRSHom.toShHom).obj N.M)
    ((modulePullback (CartesianMonoidalCategory.snd B B).left.toLRSHom.toShHom).obj N.M)
  refine (Scheme.picardClass_eq_iff (B ⊗ B).left _ _ hA ?_).1 ?_
  · exact hT
  · exact h.trans (Scheme.picardClass_tensorSheaf (B ⊗ B).left _ _ h1 h2 hT)

/-- For a translation invariant `N`, `[N] + [(-1)^*N] = 0` in `Pic`. -/
theorem cls_add_pbClass_neg_eq_zero [IsAlgClosed L] (B : Ob L) [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety L B] (N : LineBundle B)
    (hN : ∀ x : 𝟙_ (Ob L) ⟶ B, N.pbClass (translation B x) = N.cls) :
    N.cls + N.pbClass (mulN B (-1)) = 0 := by
  have h0 := LineBundle.lam_eq_zero_of_translation B N hN
    (CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)))
  unfold Poincare.lam at h0
  have e1 : CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)) ≫
      (CartesianMonoidalCategory.fst B B * CartesianMonoidalCategory.snd B B) =
      CartesianMonoidalCategory.toUnit B ≫ η[B] := by
    simp [MonObj.comp_mul, mulN]
    rfl
  have e2 : CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)) ≫ CartesianMonoidalCategory.fst B B
      = 𝟙 B := by simp
  have e3 : CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)) ≫ CartesianMonoidalCategory.snd B B
      = mulN B (-1) := by simp
  have h0' : N.pbClass (CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)) ≫
      (CartesianMonoidalCategory.fst B B * CartesianMonoidalCategory.snd B B)) -
      N.pbClass (CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)) ≫ CartesianMonoidalCategory.fst B B) -
      N.pbClass (CartesianMonoidalCategory.lift (𝟙 B) (mulN B (-1)) ≫ CartesianMonoidalCategory.snd B B) = 0 := h0
  rw [e1, e2, e3, LineBundle.pbClass_const N η[B], LineBundle.pbClass_id] at h0'
  calc N.cls + N.pbClass (mulN B (-1)) = -(0 - N.cls - N.pbClass (mulN B (-1))) := by abel
    _ = 0 := by rw [h0', neg_zero]

end KLOS.AV

end

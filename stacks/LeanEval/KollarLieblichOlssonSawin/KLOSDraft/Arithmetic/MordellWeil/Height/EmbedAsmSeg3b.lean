module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations

set_option maxSynthPendingDepth 3

/-!
# Powers of an external product (node `HT-3`, Segre half)

`(p₁^*ℒ ⊗ p₂^*ℒ)^{⊗ n} ≅ p₁^*(ℒ^{⊗ n}) ⊗ p₂^*(ℒ^{⊗ n})` on `A × A`, compared in `Pic`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

open Stacks.Groupoids
open Stacks.SheafOfModules (pullbackPicardClass picardClass schemeTensorPower
  isInvertible_schemeTensorPower isInvertible_schemeTensor schemeTensor pullbackPicardClass_congr
  pullbackPicardClass_schemeTensor picardClass_schemeTensor)
open KLOS.MordellWeil.Height

theorem nonempty_tensorPow_extProd_iso (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ] (n : ℤ)
    [IsInvertibleModule (A ⊗ A).left (extProd A ℒ)] :
    Nonempty (tensorPowModule (A ⊗ A).left (extProd A ℒ) n ≅
      extProd A (tensorPowModule A.left ℒ n)) := by
  have hL := stacksInvertible A ℒ
  have hTn := stacksInvertible A (tensorPowModule A.left ℒ n)
  have hP1 := isInvertible_pullbackOver (fst A A) ℒ hL
  have hP2 := isInvertible_pullbackOver (snd A A) ℒ hL
  have hQ1 := isInvertible_pullbackOver (fst A A) _ hTn
  have hQ2 := isInvertible_pullbackOver (snd A A) _ hTn
  have hE := isInvertible_schemeTensor (A ⊗ A).left _ _ hP1 hP2
  have hF := isInvertible_schemeTensor (A ⊗ A).left _ _ hQ1 hQ2
  have sq : ∀ g : A ⊗ A ⟶ A, pullbackPicardClass g.left (tensorPowModule A.left ℒ n)
      hTn = n • pullbackPicardClass g.left ℒ hL := by
    intro g
    refine (pullbackPicardClass_congr g.left _ _ hTn (isInvertible_schemeTensorPower A.left ℒ hL n)
      (Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ n).symm).trans ?_
    exact pullbackPicardClass_schemeTensorPower' g.left ℒ hL n
  have key : picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (schemeTensorPower (A ⊗ A).left (extProd A ℒ) hE n)
      (isInvertible_schemeTensorPower (A ⊗ A).left _ hE n) =
      picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (extProd A (tensorPowModule A.left ℒ n)) hF := by
    refine (Stacks.SheafOfModules.picardClass_schemeTensorPower (A ⊗ A).left _ hE n).trans ?_
    refine Eq.trans (congrArg (n • ·) (picardClass_schemeTensor (A ⊗ A).left _ _ hP1 hP2)) ?_
    refine Eq.trans ?_ (picardClass_schemeTensor (A ⊗ A).left _ _ hQ1 hQ2).symm
    rw [smul_add]
    exact congrArg₂ (· + ·) ((sq (fst A A)).symm ▸ rfl) ((sq (snd A A)).symm ▸ rfl)
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ hF).1 key
  exact ⟨(Stacks.PowerFamilyBridge.tensorPowerModuleIso (A ⊗ A).left (extProd A ℒ) n).symm ≪≫ e⟩

end KLOS.MordellWeil.Height.Asm

end

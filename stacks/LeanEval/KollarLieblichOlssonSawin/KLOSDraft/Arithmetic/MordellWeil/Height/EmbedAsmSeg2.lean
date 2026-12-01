module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective

set_option maxSynthPendingDepth 3

/-!
# Segre half (node `HT-3`): the parallelogram isomorphism for powers

All statements here concern `N0 := extProd A ℒ = p₁^*ℒ ⊗ p₂^*ℒ` on `A × A`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample KLOS.MordellWeil.Height
open Stacks.SheafOfModules (pullbackPicardClass picardClass schemeTensorPower isInvertible_schemeTensorPower schemeTensor pullbackPicardClass_congr picardClass_schemeTensor)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **EXTERNAL (L2).** For a symmetric invertible `ℒ`, the parallelogram isomorphism
`(m,d)^*(N0^a) ≅ N0^{2a}` for `N0 = extProd A ℒ`: from `nonempty_pullback_sumDiff_iso` applied to
`ℒ^a` (symmetric: `IsSymmetricModule.tensorPowModule`) together with
`(extProd ℒ)^a ≅ extProd (ℒ^a)` (compare Picard classes, `picardClass_eq_iff`) and
`(ℒ^a)^2 ≅ ℒ^{2a}`. -/
theorem nonempty_pullback_sumDiff_iso_tensorPow [IsAbelianVariety k A] (ℒ : A.left.Modules)
    [IsInvertibleModule A.left ℒ] (hsym : IsSymmetricModule A ℒ) (a : ℕ) :
    haveI := isInvertibleModule_extProd A ℒ
    Nonempty ((Scheme.Modules.pullback (sumDiff A).left).obj
      (tensorPowModule (A ⊗ A).left (extProd A ℒ) (a : ℤ)) ≅
      tensorPowModule (A ⊗ A).left (extProd A ℒ) ((2 * a : ℕ) : ℤ)) := by
  haveI := isInvertibleModule_extProd A ℒ
  have hL := stacksInvertible A ℒ
  have hE := stacksInvertible (A ⊗ A) (extProd A ℒ)
  have hT2 := stacksInvertible A (tensorPowModule A.left ℒ 2)
  have hQ1 := Stacks.Groupoids.isInvertible_pullbackOver (fst A A) _ hT2
  have hQ2 := Stacks.Groupoids.isInvertible_pullbackOver (snd A A) _ hT2
  have hF := Stacks.SheafOfModules.isInvertible_schemeTensor (A ⊗ A).left _ _ hQ1 hQ2
  have hP1 := Stacks.Groupoids.isInvertible_pullbackOver (fst A A) ℒ hL
  have hP2 := Stacks.Groupoids.isInvertible_pullbackOver (snd A A) ℒ hL
  have hM := Stacks.Groupoids.isInvertible_pullbackOver (sumDiff A) _ hE
  obtain ⟨e0⟩ := nonempty_pullback_sumDiff_iso A ℒ hsym
  have step1 : pullbackPicardClass (sumDiff A).left (extProd A ℒ) hE =
      picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (extProd A (tensorPowModule A.left ℒ 2)) hF := by
    rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ _ hM]
    exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hM hF).2 ⟨e0⟩
  have sq : ∀ g : A ⊗ A ⟶ A, pullbackPicardClass g.left (tensorPowModule A.left ℒ 2)
      hT2 = (2 : ℤ) • pullbackPicardClass g.left ℒ hL := by
    intro g
    refine (pullbackPicardClass_congr g.left _ _ hT2 (isInvertible_schemeTensorPower A.left ℒ hL 2)
      (Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ 2).symm).trans ?_
    exact pullbackPicardClass_schemeTensorPower' g.left ℒ hL 2
  have rhs : picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (extProd A (tensorPowModule A.left ℒ 2)) hF =
      (2 : ℤ) • pullbackPicardClass (fst A A).left ℒ hL +
        (2 : ℤ) • pullbackPicardClass (snd A A).left ℒ hL := by
    refine (picardClass_schemeTensor (A ⊗ A).left _ _ hQ1 hQ2).trans ?_
    exact congrArg₂ (· + ·) ((sq (fst A A)).symm ▸ rfl) ((sq (snd A A)).symm ▸ rfl)
  have cE : picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf (extProd A ℒ) hE =
      pullbackPicardClass (fst A A).left ℒ hL + pullbackPicardClass (snd A A).left ℒ hL :=
    picardClass_schemeTensor (A ⊗ A).left _ _ hP1 hP2
  have c2 : picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (extProd A (tensorPowModule A.left ℒ 2)) hF =
      (2 : ℤ) • picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf (extProd A ℒ) hE := by
    rw [rhs, cE, smul_add]
  have key : pullbackPicardClass (sumDiff A).left
      (schemeTensorPower (A ⊗ A).left (extProd A ℒ) hE (a : ℤ))
      (isInvertible_schemeTensorPower _ _ hE _) =
      picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (schemeTensorPower (A ⊗ A).left (extProd A ℒ) hE ((2 * a : ℕ) : ℤ))
        (isInvertible_schemeTensorPower _ _ _ _) := by
    refine (pullbackPicardClass_schemeTensorPower' (sumDiff A).left (extProd A ℒ) hE (a : ℤ)).trans ?_
    rw [step1, c2, smul_smul]
    refine Eq.trans ?_
      (Stacks.SheafOfModules.picardClass_schemeTensorPower (A ⊗ A).left (extProd A ℒ) hE
        ((2 * a : ℕ) : ℤ)).symm
    congr 1
    push_cast; ring
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ _
      (Stacks.Groupoids.isInvertible_pullbackOver _ _ (isInvertible_schemeTensorPower _ _ hE _))] at key
  obtain ⟨e2⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 key
  exact ⟨(Scheme.Modules.pullback (sumDiff A).left).mapIso
      (Stacks.PowerFamilyBridge.tensorPowerModuleIso (A ⊗ A).left (extProd A ℒ) _).symm ≪≫ e2 ≪≫
    Stacks.PowerFamilyBridge.tensorPowerModuleIso (A ⊗ A).left (extProd A ℒ) _⟩

end KLOS.MordellWeil.Height.Asm

end

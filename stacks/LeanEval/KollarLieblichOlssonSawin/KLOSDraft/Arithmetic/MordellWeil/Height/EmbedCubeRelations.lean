module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.LineBundles
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowRank
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

set_option maxSynthPendingDepth 3

/-!
# Cube-theorem consequences in `Scheme.Modules` language (node `HT-3`)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

open Stacks.Groupoids Stacks.Ample
open Stacks.SheafOfModules (pullbackPicardClass picardClass schemeTensorPower isInvertible_schemeTensorPower schemeTensor pullbackPicardClass_congr pullbackPicardClass_schemeTensor pullbackPicardClass_comp picardClass_schemeTensor)

/-- `ℒ` is symmetric: `[-1]^*ℒ ≅ ℒ`. -/
def IsSymmetricModule (ℒ : A.left.Modules) : Prop :=
  Nonempty ((Scheme.Modules.pullback (ι : A ⟶ A).left).obj ℒ ≅ ℒ)

open Stacks.SheafOfModules in
theorem pullbackPicardClass_schemeTensorPower' {X Y : Scheme.{u}} (φ : X ⟶ Y)
    (L : SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))
    (hL : Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatIsSheaf L) (n : ℤ) :
    pullbackPicardClass φ (schemeTensorPower Y L hL n) (isInvertible_schemeTensorPower Y L hL n) =
      n • pullbackPicardClass φ L hL := by
  have key : ∀ m k : ℤ, m + 1 = k →
      pullbackPicardClass φ (schemeTensorPower Y L hL k) (isInvertible_schemeTensorPower Y L hL k) =
        pullbackPicardClass φ (schemeTensorPower Y L hL m) (isInvertible_schemeTensorPower Y L hL m)
          + pullbackPicardClass φ L hL := by
    intro m k hk
    have inst := @TensorPower.isEquivalence_tensorRightFunctor _ _ _ Y.presheaf Y.ringCatIsSheaf _ _ L hL
    rw [← pullbackPicardClass_schemeTensor φ _ L (isInvertible_schemeTensorPower Y L hL m) hL]
    exact pullbackPicardClass_congr φ _ _ _ _
      ((@TensorPower.tensorPowerSuccIso _ _ _ Y.presheaf Y.ringCatIsSheaf _ _ L inst m ≪≫
        @TensorPower.tensorPowerReindex _ _ _ Y.presheaf Y.ringCatIsSheaf _ _ L inst _ _ hk).symm)
  induction n using Int.induction_on with
  | zero =>
      rw [zero_smul]
      exact pullbackPicardClass_unit φ _
  | succ i ih => rw [key i _ rfl, ih, add_smul, one_smul]
  | pred i ih =>
      have h1 := key (-(i : ℤ) - 1) (-(i : ℤ)) (by ring)
      rw [ih] at h1
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq h1.symm

/-- Translation of invertibility. -/
theorem stacksInvertible (ℒ : A.left.Modules) [h : IsInvertibleModule A.left ℒ] :
    Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf ℒ :=
  Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ h

/-- Symmetry in terms of Picard classes. -/
theorem IsSymmetricModule.class_eq {ℒ : A.left.Modules} [IsInvertibleModule A.left ℒ]
    (hsym : IsSymmetricModule A ℒ) :
    pullbackPicardClass (ι : A ⟶ A).left ℒ (stacksInvertible A ℒ) =
      picardClass A.left.presheaf A.left.ringCatIsSheaf ℒ (stacksInvertible A ℒ) := by
  obtain ⟨e⟩ := hsym
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2 ⟨e⟩

/-- The Picard class of `[n]^*ℒ` for symmetric `ℒ`: `n² [ℒ]`. -/
theorem pullbackPicardClass_zpow_symm (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ]
    [AlgebraicGeometry.IsAbelianVariety k A] (hsym : IsSymmetricModule A ℒ) (n : ℤ) :
    pullbackPicardClass ((𝟙 A : A ⟶ A) ^ n).left ℒ (stacksInvertible A ℒ) =
      (n * n) • picardClass A.left.presheaf A.left.ringCatIsSheaf ℒ (stacksInvertible A ℒ) := by
  have hL := stacksInvertible A ℒ
  have hcube : HasTheoremOfTheCube A := Stacks.Groupoids.hasTheoremOfTheCube k A
  have key : pullbackPicardClass ((𝟙 A : A ⟶ A) ^ n).left ℒ hL = _ :=
    zpowIdPicardClass_eq A ℒ hL hcube n
  rw [hsym.class_eq, ← add_smul, triangularNumber_add_triangularNumber_neg] at key
  exact key

/-- **`[n]^*ℒ ≅ ℒ^{⊗ n²}` for a symmetric invertible `ℒ`** on an abelian variety (cube theorem). -/
theorem nonempty_pullback_zpow_iso_tensorPow (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ]
    [AlgebraicGeometry.IsAbelianVariety k A]
    (hsym : IsSymmetricModule A ℒ) (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 A : A ⟶ A) ^ n).left).obj ℒ ≅
      tensorPowModule A.left ℒ (n * n)) := by
  have hL := stacksInvertible A ℒ
  have key := pullbackPicardClass_zpow_symm A ℒ hsym n
  rw [← Stacks.SheafOfModules.picardClass_schemeTensorPower A.left _ hL (n * n),
    Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ _
      (isInvertible_pullbackOver _ _ hL)] at key
  obtain ⟨e2⟩ := (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf _ _ _ _).1
    key
  exact ⟨e2 ≪≫ Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ _⟩

/-- **`[n]^*(ℒ^{⊗ m}) ≅ ℒ^{⊗ m n²}`** for a symmetric invertible `ℒ`. -/
theorem nonempty_pullback_zpow_iso_tensorPow_pow (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ]
    [AlgebraicGeometry.IsAbelianVariety k A]
    (hsym : IsSymmetricModule A ℒ) (n m : ℤ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 A : A ⟶ A) ^ n).left).obj (tensorPowModule A.left ℒ m) ≅
      tensorPowModule A.left ℒ (m * (n * n))) := by
  have hL := stacksInvertible A ℒ
  have key : pullbackPicardClass ((𝟙 A : A ⟶ A) ^ n).left
      (schemeTensorPower A.left ℒ hL m) (isInvertible_schemeTensorPower A.left ℒ hL m) =
      picardClass A.left.presheaf A.left.ringCatIsSheaf
        (schemeTensorPower A.left ℒ hL (m * (n * n))) (isInvertible_schemeTensorPower _ _ _ _) :=
    (pullbackPicardClass_schemeTensorPower' _ ℒ hL m).trans
      ((congrArg (m • ·) (pullbackPicardClass_zpow_symm A ℒ hsym n)).trans
        ((smul_smul _ _ _).trans
          (Stacks.SheafOfModules.picardClass_schemeTensorPower A.left ℒ hL (m * (n * n))).symm))
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ _
      (isInvertible_pullbackOver _ _ (isInvertible_schemeTensorPower A.left ℒ hL m))] at key
  obtain ⟨e2⟩ := (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf _ _ _ _).1
    key
  exact ⟨(Scheme.Modules.pullback ((𝟙 A : A ⟶ A) ^ n).left).mapIso
      (Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ m).symm ≪≫ e2 ≪≫
    Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ _⟩

/-- **Powers of a symmetric module are symmetric.** -/
theorem IsSymmetricModule.tensorPowModule {ℒ : A.left.Modules} [IsInvertibleModule A.left ℒ]
    (hsym : IsSymmetricModule A ℒ) (m : ℤ) :
    IsSymmetricModule A (Stacks.Ample.tensorPowModule A.left ℒ m) := by
  have hL := stacksInvertible A ℒ
  have hT := isInvertible_schemeTensorPower A.left ℒ hL m
  have c1 : pullbackPicardClass (ι : A ⟶ A).left (schemeTensorPower A.left ℒ hL m) hT =
      picardClass A.left.presheaf A.left.ringCatIsSheaf (schemeTensorPower A.left ℒ hL m) hT := by
    exact (pullbackPicardClass_schemeTensorPower' _ ℒ hL m).trans
      ((congrArg (m • ·) hsym.class_eq).trans
        (Stacks.SheafOfModules.picardClass_schemeTensorPower A.left ℒ hL m).symm)
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ _
    (isInvertible_pullbackOver _ _ hT)] at c1
  obtain ⟨e⟩ := (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf _ _ _ _).1
    c1
  let isoP : Stacks.Ample.tensorPowModule A.left ℒ m ≅ schemeTensorPower A.left ℒ hL m :=
    (Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ m).symm
  exact ⟨(Scheme.Modules.pullback (ι : A ⟶ A).left).mapIso isoP ≪≫ e ≪≫ isoP.symm⟩

/-- The symmetrization `ℒ ⊗ [-1]^*ℒ` is symmetric. -/
theorem isSymmetricModule_symmetrize (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ] :
    IsSymmetricModule A (symmetrize A ℒ) := by
  have hL := stacksInvertible A ℒ
  have h := pullbackPicardClass_inv_symmetrize A ℒ hL
  rw [Stacks.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ _
    (isInvertible_pullbackOver _ _ (isInvertible_symmetrize A ℒ hL))] at h
  exact (Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf _ _ _ _).1
    h

/-- An abelian variety carries a symmetric ample invertible module
(`ℒ = 𝒩 ⊗ [-1]^*𝒩`, `exists_isAmple_modules_of_isAbelianVariety`, `isAmple_symmetrize`). -/
theorem exists_symmetric_ample [AlgebraicGeometry.IsAbelianVariety k A] :
    ∃ (ℒ : A.left.Modules) (_ : IsInvertibleModule A.left ℒ),
      Stacks.Ample.IsAmple A.left ℒ ∧ IsSymmetricModule A ℒ := by
  obtain ⟨N, hN, hamp⟩ := exists_isAmple_modules_of_isAbelianVariety A
  have : IsInvertibleModule A.left N := hN
  have hS := isInvertible_symmetrize_ag A N
  refine ⟨symmetrize A N, hS, ?_, isSymmetricModule_symmetrize A N⟩
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr (isAmple_symmetrize A N hamp)

/-- The morphism `(m, d) : A × A ⟶ A × A`, `(x, y) ↦ (x + y, x - y)`. -/
def sumDiff : A ⊗ A ⟶ A ⊗ A :=
  lift (fst A A * snd A A) (fst A A * (snd A A)⁻¹)

/-- The exterior product `p₁^*ℒ ⊗ p₂^*ℒ` on `A × A`. -/
abbrev extProd (ℒ : A.left.Modules) : (A ⊗ A).left.Modules :=
  schemeTensor (A ⊗ A).left ((Scheme.Modules.pullback (fst A A).left).obj ℒ)
    ((Scheme.Modules.pullback (snd A A).left).obj ℒ)

/-- **Parallelogram law for a symmetric invertible module**:
`(m,d)^*(p₁^*ℒ ⊗ p₂^*ℒ) ≅ p₁^*ℒ² ⊗ p₂^*ℒ²` on `A × A`. -/
theorem nonempty_pullback_sumDiff_iso (ℒ : A.left.Modules) [IsInvertibleModule A.left ℒ]
    [AlgebraicGeometry.IsAbelianVariety k A] (hsym : IsSymmetricModule A ℒ) :
    Nonempty ((Scheme.Modules.pullback (sumDiff A).left).obj (extProd A ℒ) ≅
      extProd A (tensorPowModule A.left ℒ 2)) := by
  have hL := stacksInvertible A ℒ
  have hT2 := stacksInvertible A (tensorPowModule A.left ℒ 2)
  have hcube : HasTheoremOfTheCube A := Stacks.Groupoids.hasTheoremOfTheCube k A
  have hP1 := isInvertible_pullbackOver (fst A A) ℒ hL
  have hP2 := isInvertible_pullbackOver (snd A A) ℒ hL
  have hQ1 := isInvertible_pullbackOver (fst A A) _ hT2
  have hQ2 := isInvertible_pullbackOver (snd A A) _ hT2
  have hE := Stacks.SheafOfModules.isInvertible_schemeTensor (A ⊗ A).left _ _ hP1 hP2
  have hF := Stacks.SheafOfModules.isInvertible_schemeTensor (A ⊗ A).left _ _ hQ1 hQ2
  -- the parallelogram law in `Pic`
  have par := parallelogram_class A hcube ℒ hL hsym.class_eq
  -- squares
  have sq : ∀ g : A ⊗ A ⟶ A, pullbackPicardClass g.left (tensorPowModule A.left ℒ 2)
      hT2 = (2 : ℤ) • pullbackPicardClass g.left ℒ hL := by
    intro g
    refine (pullbackPicardClass_congr g.left _ _ hT2 (isInvertible_schemeTensorPower A.left ℒ hL 2)
      (Stacks.PowerFamilyBridge.tensorPowerModuleIso A.left ℒ 2).symm).trans ?_
    exact pullbackPicardClass_schemeTensorPower' g.left ℒ hL 2
  have hm := (lift_fst (fst A A * snd A A) (fst A A * (snd A A)⁻¹))
  have hd := (lift_snd (fst A A * snd A A) (fst A A * (snd A A)⁻¹))
  have lhs : pullbackPicardClass (sumDiff A).left (extProd A ℒ) hE =
      pullbackPicardClass (fst A A * snd A A).left ℒ hL +
        pullbackPicardClass (fst A A * (snd A A)⁻¹).left ℒ hL := by
    refine (pullbackPicardClass_schemeTensor (sumDiff A).left _ _ hP1 hP2).trans ?_
    have e1 : (sumDiff A).left ≫ (fst A A).left = (fst A A * snd A A).left := by
      rw [← Over.comp_left, sumDiff, hm]
    have e2 : (sumDiff A).left ≫ (snd A A).left = (fst A A * (snd A A)⁻¹).left := by
      rw [← Over.comp_left, sumDiff, hd]
    have c1 := pullbackPicardClass_comp (sumDiff A).left (fst A A).left ℒ hL hP1
    have c2 := pullbackPicardClass_comp (sumDiff A).left (snd A A).left ℒ hL hP2
    rw [e1] at c1
    rw [e2] at c2
    exact congrArg₂ (· + ·) c1.symm c2.symm
  have rhs : picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (extProd A (tensorPowModule A.left ℒ 2)) hF =
      (2 : ℤ) • pullbackPicardClass (fst A A).left ℒ hL +
        (2 : ℤ) • pullbackPicardClass (snd A A).left ℒ hL := by
    refine (picardClass_schemeTensor (A ⊗ A).left _ _ hQ1 hQ2).trans ?_
    exact congrArg₂ (· + ·) ((sq (fst A A)).symm ▸ rfl) ((sq (snd A A)).symm ▸ rfl)
  have hM := isInvertible_pullbackOver (sumDiff A) _ hE
  have fin : pullbackPicardClass (sumDiff A).left (extProd A ℒ) hE =
      picardClass (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
        (extProd A (tensorPowModule A.left ℒ 2)) hF := by
    rw [lhs, par, rhs, two_nsmul, two_nsmul]
    simp only [Nat.cast_ofNat, two_smul]
  exact (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ hM hF).1 fin

end KLOS.MordellWeil.Height

end

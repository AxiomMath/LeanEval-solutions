module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.CubeRelation
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullback
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowPullbackSymmetric
public import StacksFrontier.AlgebraicGeometry.Cube.TheoremOfTheCube

set_option maxSynthPendingDepth 3

/-!
# Line-bundle relations on an abelian variety (inputs to `AV-poly`)

Node `AV-par` of `blueprint/B-MWheight.md`.  The other two line bundle inputs already exist in
StacksDraft: an ample invertible module (`exists_isAmple_modules_of_isAbelianVariety`) and
`[2]^*𝓝 ≅ 𝓝^{⊗4}` for the symmetrisation `𝓝 = ℒ ⊗ [-1]^*ℒ`
(`nonempty_zpowId_pullback_symmetrize_iso`, `Stacks.Cube.hasTheoremOfTheCube`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Stacks.SheafOfModules (picardClass pullbackPicardClass)

universe u

namespace KLOS.MordellWeil.Height

open Stacks.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- (AV-par) **The parallelogram law for a symmetric invertible module** `𝓝` on an abelian
variety with the theorem of the cube: on `A × A`,
`m^*𝓝 ⊗ d^*𝓝 ≅ p₁^*𝓝² ⊗ p₂^*𝓝²`, in `Pic(A × A)`.  Proof: cube relation
(`pullbackPicardClass_cubeRelation`) for `a = p₁, b = p₂, c = p₂⁻¹`, with
`pullbackPicardClass 1 = 0` (`pullbackPicardClass_one`) and `[-1]^*𝓝 ~ 𝓝`. -/
theorem parallelogram_class [AlgebraicGeometry.IsAbelianVariety k A]
    (hcube : HasTheoremOfTheCube A)
    (N : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
    (hN : Stacks.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf N)
    (hsym : pullbackPicardClass (ι : A ⟶ A).left N hN =
      picardClass A.left.presheaf A.left.ringCatIsSheaf N hN) :
    pullbackPicardClass (fst A A * snd A A).left N hN +
        pullbackPicardClass (fst A A * (snd A A)⁻¹).left N hN =
      2 • pullbackPicardClass (fst A A).left N hN +
        2 • pullbackPicardClass (snd A A).left N hN := by
  have cube := pullbackPicardClass_cubeRelation A hcube N hN (fst A A) (snd A A) (snd A A)⁻¹
  have h1 : fst A A * snd A A * (snd A A)⁻¹ = fst A A := by simp
  have h2 : snd A A * (snd A A)⁻¹ = 1 := by simp
  rw [h1, h2, pullbackPicardClass_one] at cube
  have h3 : pullbackPicardClass ((snd A A)⁻¹).left N hN =
      pullbackPicardClass (snd A A).left N hN := by
    have e : (snd A A)⁻¹ = snd A A ≫ (ι : A ⟶ A) := Hom.inv_def (snd A A)
    have hι := isInvertible_pullbackOver (ι : A ⟶ A) N hN
    obtain ⟨e0⟩ := (Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).1 hsym
    rw [e, Over.comp_left, Stacks.SheafOfModules.pullbackPicardClass_comp _ _ N hN hι]
    exact Stacks.SheafOfModules.pullbackPicardClass_congr _ _ _ hι hN e0
  rw [h3, add_zero] at cube
  rw [two_nsmul, two_nsmul]
  refine cube.symm.trans ?_
  abel

end KLOS.MordellWeil.Height

end

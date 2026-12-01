module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteOfAmplePullback
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.ZPowRank
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# `M ⊗ (-1)^*M` is nontrivial for ample `M` on a positive-dimensional abelian variety
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

/-- A scheme which is integral, quasi-affine and proper over a field has at most one point. -/
theorem subsingleton_of_isQuasiAffine_of_isProper {F : Scheme.{u}} {K : Type u} [Field K]
    (g : F ⟶ Spec (.of K)) [F.IsQuasiAffine] [IsProper g] [IsIntegral F] : Subsingleton F := by
  have hF : IsAffine F := isAffine_of_isQuasiAffine_of_universallyClosed g
  have hfin : IsFinite g := IsFinite.iff_isProper_and_isAffineHom.2 ⟨inferInstance, inferInstance⟩
  let e := F.isoSpec
  let g' : Spec Γ(F, ⊤) ⟶ Spec (.of K) := e.inv ≫ g
  have hg' : IsFinite g' := inferInstance
  let φ : CommRingCat.of K ⟶ Γ(F, ⊤) := Spec.preimage g'
  have hφg : Spec.map φ = g' := Spec.map_preimage g'
  have hφ : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (hφg ▸ hg')
  letI : Algebra K Γ(F, ⊤) := φ.hom.toAlgebra
  haveI : Module.Finite K Γ(F, ⊤) := hφ
  haveI : Algebra.IsIntegral K Γ(F, ⊤) := Algebra.IsIntegral.of_finite K _
  haveI : IsDomain Γ(F, ⊤) := inferInstance
  have hfield : IsField Γ(F, ⊤) := isField_of_isIntegral_of_isField' (Field.toIsField K)
  letI : Field Γ(F, ⊤) := hfield.toField
  have hsub : Subsingleton (Spec Γ(F, ⊤)) := ⟨fun a b => PrimeSpectrum.ext
    ((@Ideal.eq_bot_of_prime _ _ a.asIdeal a.isPrime).trans
      (@Ideal.eq_bot_of_prime _ _ b.asIdeal b.isPrime).symm)⟩
  exact e.hom.homeomorph.injective.subsingleton
variable {L : Type u} [Field L]

/-- **C-b.4.** On a positive-dimensional abelian variety, an ample `M` has
`M ⊗ (-1)^*M` nontrivial in `Pic`. -/
theorem LineBundle.cls_add_pbClass_neg_ne_zero' (Y : Ob L) [GrpObj Y] [IsCommMonObj Y]
    [IsAbelianVariety L Y] (hY : Nontrivial Y.left) (M : LineBundle Y) (hM : M.IsAmple) :
    M.cls + M.pbClass (mulN Y (-1)) ≠ 0 := by
  intro h0
  have hι : mulN Y (-1) = (ι : Y ⟶ Y) := by
    unfold mulN
    exact CategoryTheory.GrpObj.zpow_id_neg_one Y
  have hcls : Stacks.SheafOfModules.picardClass Y.left.presheaf Y.left.ringCatIsSheaf
      (Stacks.Groupoids.symmetrize Y M.M) (Stacks.Groupoids.isInvertible_symmetrize Y M.M M.inv)
      = 0 := by
    rw [Stacks.Groupoids.picardClass_symmetrize]
    rw [hι] at h0
    exact h0
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible Y.left.toRingedSpace.presheaf
      (structureSheafRing Y.left.toRingedSpace).property M.M :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ M.inv
  have hamp := Stacks.Groupoids.isAmple_symmetrize Y M.M hM
  have hN := Stacks.Groupoids.isInvertible_symmetrize Y M.M M.inv
  letI : Stacks.Ample.IsInvertibleModule Y.left (Stacks.Groupoids.symmetrize Y M.M) := hN
  have hamp' : Stacks.Ample.IsAmple Y.left (Stacks.Groupoids.symmetrize Y M.M) :=
    (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr hamp
  have htriv := (Stacks.SheafOfModules.picardClass_eq_zero_iff Y.left.presheaf
    Y.left.ringCatIsSheaf _ _).mp hcls
  obtain ⟨e⟩ := htriv
  have hqa : Y.left.IsQuasiAffine :=
    (Stacks.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule Y.left _ e).mpr hamp'
  have : Subsingleton Y.left :=
    subsingleton_of_isQuasiAffine_of_isProper Y.hom
  exact not_nontrivial_iff_subsingleton.mpr this hY

end KLOS.AV

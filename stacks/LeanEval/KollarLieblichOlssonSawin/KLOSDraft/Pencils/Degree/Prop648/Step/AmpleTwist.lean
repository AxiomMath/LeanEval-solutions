module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Step.Kleiman
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.AmpleTwist
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Basic
public import StacksFrontier.AlgebraicGeometry.AmplePowers.TensorPowerAmple
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample
public import StacksFrontier.AlgebraicGeometry.AmpleThickeningDevissage.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.QuasicoherentIdeal

set_option maxSynthPendingDepth 3

/-!
# Ample twists (Stacks 0892 (1) for `f = 𝟙_X`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
open KLOS.P648.AmpleTwist (tens tens_inv)

universe u

namespace KLOS.P648.Step

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

instance tensorPower_inv_aux (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L n) :=
  Stacks.SheafOfModules.Invertible.tensorPower_isInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L n

instance tens_tensorPower_inv_aux (P L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (n : ℤ) :
    SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (tens P (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L n)) :=
  tens_inv P _

section

variable [IsIntegral X] [IsLocallyNoetherian X] [IsProper f]

theorem exists_ample_twist_threshold (hX : NPVar X k f) (H : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 H]
    (hH : Scheme.Modules.IsAmple X H) (P : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    ∃ n : ℕ, ∀ a : ℕ, n ≤ a →
      Scheme.Modules.IsAmple X (tens P
        (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H (a : ℤ))) := by
  have hH' : Stacks.Ample.IsAmple X H := Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H hH
  have hrel : Stacks.RelativeAmple.IsRelativelyAmple (𝟙 X) P := by
    refine ⟨inferInstance, fun V hV => ?_⟩
    have hV' : IsAffineOpen ((𝟙 X) ⁻¹ᵁ V) := by simpa using hV
    haveI : IsAffine ((𝟙 X) ⁻¹ᵁ V).toScheme := hV'
    haveI := Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback
      (((𝟙 X) ⁻¹ᵁ V).ι.toLRSHom.toShHom) P
    exact Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple _ _
      (Scheme.Modules.isAmple_of_isAffine_of_isInvertible _)
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple (𝟙 X) P H hrel hH'
  refine ⟨n, fun a ha => ?_⟩
  have h1 := hn a ha
  let e : Stacks.AmplePullbackPart1.tensorPullbackPowModule (𝟙 X) P H a ≅
      tens P (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H (a : ℤ)) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl P)
      (Stacks.AmpleThickeningDevissage.pullbackModuleIdIso X _ ≪≫
        (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X H (a : ℤ)).symm)
  exact Scheme.Modules.isAmple_of_iso e (Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X _ h1)

theorem exists_ample_twist_aux (hX : NPVar X k f) (P : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    ∃ (B : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B),
      Scheme.Modules.IsAmple X B ∧ Scheme.Modules.IsAmple X (tens P B) := by
  obtain ⟨H, hHi, hH⟩ := NPVar.exists_ample hX
  obtain ⟨n, hn⟩ := exists_ample_twist_threshold hX H hH P
  refine ⟨Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H ((n + 1 : ℕ) : ℤ),
    inferInstance, ?_, hn (n + 1) (by omega)⟩
  have hH' : Stacks.Ample.IsAmple X H := Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H hH
  have h2 := Stacks.AmplePowers.isAmple_tensorPowModule_of_isAmple H (n + 1) (by omega) hH'
  have h3 := Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple X _ h2
  exact Scheme.Modules.isAmple_of_iso
    (Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso X H ((n + 1 : ℕ) : ℤ)).symm h3

end

end KLOS.P648.Step

end

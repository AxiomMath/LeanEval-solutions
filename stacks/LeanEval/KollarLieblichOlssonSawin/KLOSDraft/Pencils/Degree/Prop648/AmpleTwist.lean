module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import StacksFrontier.AlgebraicGeometry.AmplePullbackDatum.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleTransport.Basic
public import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.QuasicoherentIdeal
public import StacksFrontier.AlgebraicGeometry.AmpleThickeningAscent.FiniteOrder

set_option maxSynthPendingDepth 3

/-!
# Ample twists of invertible sheaves

Helper for Proposition 6.48 (degree comparison for pencils): on a projective integral
variety `X` over a field, every invertible sheaf `P` has an ample twist `B` such that both `B`
and `P ⊗ B` are ample. We also record that every invertible sheaf is relatively ample over the
identity of a compact scheme, and the abbreviation `tens` for the tensor product of modules.

## Main results
* `KLOS.P648.AmpleTwist.hrel` : an invertible sheaf on a compact scheme is relatively ample for `𝟙 X`.
* `KLOS.P648.AmpleTwist.tens` : the tensor product of two sheaves of modules.
* `KLOS.P648.AmpleTwist.exists_ample_twist` : for `P` invertible on a projective `NPVar`, there is an
  invertible `B` with `B` and `P ⊗ B` both ample.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Order Classical
universe u
namespace KLOS.P648.AmpleTwist
variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem hrel (X : Scheme.{u}) [CompactSpace X] (P : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    Stacks.RelativeAmple.IsRelativelyAmple (𝟙 X) P := by
  refine ⟨inferInstance, fun V hV => ?_⟩
  haveI : IsAffine (𝟙 X ⁻¹ᵁ V).toScheme := hV
  haveI : CompactSpace (𝟙 X ⁻¹ᵁ V).toScheme := inferInstance
  have := Scheme.Modules.isAmple_of_isAffine_of_isInvertible
    ((Scheme.Modules.pullback (𝟙 X ⁻¹ᵁ V).ι).obj P)
  exact Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple _ _ this
/-- The tensor product of two sheaves of modules on `X`. -/
abbrev tens (P Q : X.Modules) : X.Modules := Stacks.RelativeVeryAmple.tensorModules X P Q

instance tens_inv (P Q : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P]
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 Q] :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tens P Q) :=
  Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf _ P Q

/-- **Stacks 0892 (1) for `f = 𝟙_X`.** On a projective `NPVar`, every invertible sheaf `P` becomes
ample after tensoring with a suitable ample invertible sheaf `B = H^{n+1}`. -/
theorem exists_ample_twist [IsIntegral X] [IsLocallyNoetherian X] (hX : NPVar X k f)
    (P : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 P] :
    ∃ (B : X.Modules) (_ : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B),
      Scheme.Modules.IsAmple X B ∧ Scheme.Modules.IsAmple X (tens P B) := by
  obtain ⟨H, iH, hH⟩ := NPVar.exists_ample hX
  haveI : CompactSpace X := hH.1
  have hHs : Stacks.Ample.IsAmple X H := Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H hH
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple (𝟙 X) P H (hrel X P) hHs
  have h1 := hn (n + 1) (Nat.le_succ n)
  set B := Stacks.Ample.tensorPowModule X H ((n + 1 : ℕ) : ℤ) with hB
  have hBa : Stacks.Ample.IsAmple X B :=
    Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple H (n + 1) (Nat.succ_pos n) hHs
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule (𝟙 X) P H (n + 1) ≅ tens P B :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl P)
      ((Stacks.PullbackPseudofunctor.modulePullbackIdIso X.toRingedSpace).app B)
  haveI iB : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 B := inferInstance
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tens P B) := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X (Stacks.AmplePullbackPart1.tensorPullbackPowModule (𝟙 X) P H (n + 1)) :=
    inferInstance
  refine ⟨B, iB, Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _ hBa, ?_⟩
  exact Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _
    ((Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp h1)

end KLOS.P648.AmpleTwist
end

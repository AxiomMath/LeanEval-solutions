module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.AmpleTwist
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.TensorPowerClass

set_option maxSynthPendingDepth 3

/-!
# Hodge leaf: `P ⊗ H^m` is ample for `m ≫ 0` (Stacks 0892 (1), threshold form)

Same proof as `AmpleTwist.exists_ample_twist`, keeping the threshold.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

open KLOS.P648.AmpleTwist (tens hrel)

attribute [local instance] Inv.isInvertible

variable {X : Scheme.{u}}

/-- `H^{⊗m}` as a bundled invertible sheaf. -/
def Hpow (H : Inv X) (m : ℕ) : Inv X :=
  ⟨Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ),
    haveI := H.2
    Stacks.SheafOfModules.Invertible.tensorPower_isInvertible X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ)⟩

/-- `P ⊗ H^{⊗m}` as a bundled invertible sheaf. -/
def Am (P H : Inv X) (m : ℕ) : Inv X :=
  ⟨tens P.1 (Hpow H m).1, haveI := P.2; haveI := (Hpow H m).2; AmpleTwist.tens_inv _ _⟩

theorem exists_threshold_tpow (P H : Inv X) (hH : Scheme.Modules.IsAmple X H.1) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → Scheme.Modules.IsAmple X (Am P H m).1 := by
  haveI : CompactSpace X := hH.1
  have hHs : Stacks.Ample.IsAmple X H.1 :=
    Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple X H.1 hH
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isAmple (𝟙 X) P.1 H.1
    (hrel X P.1) hHs
  refine ⟨n, fun m hm => ?_⟩
  show Scheme.Modules.IsAmple X (tens P.1 (Hpow H m).1)
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (Hpow H m).1 := (Hpow H m).2
  have h1 := hn m hm
  set B := Stacks.Ample.tensorPowModule X H.1 (m : ℤ) with hB
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule (𝟙 X) P.1 H.1 m ≅ tens P.1 B :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl P.1)
      ((Stacks.PullbackPseudofunctor.modulePullbackIdIso X.toRingedSpace).app B)
  have e2 : Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 H.1 (m : ℤ) ≅ B :=
    Stacks.PowerFamilyBridge.tensorPowerModuleIso X H.1 (m : ℤ)
  have e3 : tens P.1 (Hpow H m).1 ≅ tens P.1 B :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl P.1) e2
  haveI : Stacks.Ample.IsInvertibleModule X
      (Stacks.AmplePullbackPart1.tensorPullbackPowModule (𝟙 X) P.1 H.1 m) := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X (tens P.1 B) := inferInstance
  haveI : Stacks.Ample.IsInvertibleModule X (tens P.1 (Hpow H m).1) := inferInstance
  exact Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple _ _
    ((Stacks.RelativeVeryAmple.isAmple_congr _ _ e3).mpr
      ((Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp h1))

end KLOS.P648.Hodge

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Emb2
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistTransport
public import StacksFrontier.AlgebraicGeometry.TwistChartLocality.ChartGamma
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneTwistSequence
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Basic
public import StacksFrontier.AlgebraicGeometry.TwistTensor.PullbackTwistPower
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal

set_option maxSynthPendingDepth 3

/-!
# Twist bridge: `ι^*O(1)` (base-change model) versus `ι^*𝒪(1)` (`Proj`-model)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.SheafOfModules.Invertible (tensorPower)

universe u

namespace KLOS.Chow.N1.Calc.Emb2

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {m : ℕ}

/-- `O1 ι ≅ ι^*𝒪(1)` where `𝒪(1)` is the twisting sheaf of the `Proj`-model. -/
theorem nonempty_O1_iso (ι : X ⟶ PS m k) :
    Nonempty (O1 ι ≅ (Scheme.Modules.pullback ι).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1)) := by
  have h := Stacks.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport k m 1
  obtain ⟨e⟩ := nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv k m 1 h
  refine ⟨?_⟩
  unfold O1
  refine ((Scheme.Modules.pullback (ι ≫ (projModelIso k m).hom)).mapIso e) ≪≫
    (Scheme.Modules.pullbackComp (ι ≫ (projModelIso k m).hom) (projModelIso k m).inv).app _ ≪≫
    (Scheme.Modules.pullbackCongr (by simp)).app _

/-- `j^*𝒪(n) ≅ (j^*𝒪(1))^{⊗ n}` for `j : Z ⟶ ℙ^m_k`, `n : ℕ`. -/
theorem nonempty_pullback_twist_iso_tensorPower {Z : Scheme.{u}} (j : Z ⟶ PS m k)
    [Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback j).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1))] (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback j).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ)) ≅
      tensorPower Z.presheaf Z.ringCatSheaf.2
        ((Scheme.Modules.pullback j).obj
          (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1)) (n : ℤ)) := by
  have hgen := MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (m + 1)) k
  let e1 := Stacks.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf
    (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) hgen (n : ℤ)
  exact ⟨((Scheme.Modules.pullback j).mapIso e1.symm) ≪≫
    Stacks.AlgebraicGeometry.HyperplaneTwistSequence.pullbackTensorPowModuleIntIso j _ (n : ℤ) ≪≫
    (Stacks.PowerFamilyBridge.tensorPowerModuleIso Z _ (n : ℤ)).symm⟩

/-- **Twist bridge.** For `i : Z ⟶ X` and `ι : X ⟶ ℙ^m_k`, `(i ≫ ι)^*𝒪(n) ≅ (i^*O1 ι)^{⊗ n}`. -/
theorem nonempty_pullback_twist_iso_O1 {Z : Scheme.{u}} (i : Z ⟶ X) (ι : X ⟶ PS m k)
    [Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback i).obj (O1 ι))] (n : ℕ) :
    Nonempty ((Scheme.Modules.pullback (i ≫ ι)).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) (n : ℤ)) ≅
      tensorPower Z.presheaf Z.ringCatSheaf.2 ((Scheme.Modules.pullback i).obj (O1 ι)) (n : ℤ)) := by
  obtain ⟨e0⟩ := nonempty_O1_iso ι
  let e1 : (Scheme.Modules.pullback i).obj (O1 ι) ≅ (Scheme.Modules.pullback (i ≫ ι)).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1) :=
    (Scheme.Modules.pullback i).mapIso e0 ≪≫ (Scheme.Modules.pullbackComp i ι).app _
  haveI : Stacks.Ample.IsInvertibleModule Z ((Scheme.Modules.pullback (i ≫ ι)).obj
      (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k) 1)) :=
    Stacks.UFDExtensionGlobal.isInvertible_of_iso e1 ‹_›
  obtain ⟨e2⟩ := nonempty_pullback_twist_iso_tensorPower (k := k) (i ≫ ι) n
  exact ⟨e2 ≪≫ Stacks.AlgebraicGeometry.PullbackTwistPower.tensorPowerModuleCongr e1.symm (n : ℤ)⟩

end KLOS.Chow.N1.Calc.Emb2

end

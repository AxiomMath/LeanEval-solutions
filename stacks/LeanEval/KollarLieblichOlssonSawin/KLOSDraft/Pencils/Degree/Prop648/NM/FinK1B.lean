module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinK1A
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.NM.FinBPF
public import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
public import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CohomologicalCriterion
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.OverField
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Serre vanishing on the zero scheme
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Stacks.Ample

universe u

namespace KLOS.P648.NM

attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable (k : Type u) [Field k]

theorem serre_on_zeroScheme {Y D : Scheme.{u}} (ι : D ⟶ Y) [IsClosedImmersion ι]
    {g : Y ⟶ Spec (.of k)} [IsProper g]
    (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hD : Scheme.Modules.IsAmple D ((Scheme.Modules.pullback ι).obj L)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      IsZero (cohomologyOverField k g ((Scheme.Modules.pushforward ι).obj
        ((Scheme.Modules.pullback ι).obj (tensorPowModule Y L (n : ℤ)))) 1) := by
  haveI : IsInvertibleModule Y L :=
    inferInstanceAs (SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L)
  haveI : IsInvertibleModule D ((Scheme.Modules.pullback ι).obj L) :=
    Stacks.Chow.GenuineChern.isInvertible_pullback ι L
  haveI : IsProper (ι ≫ g) := inferInstance
  haveI : LocallyOfFiniteType (ι ≫ g) := IsProper.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian (ι ≫ g)
  have hOcoh : SheafOfModules.IsCoherent (SheafOfModules.unit D.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  obtain ⟨n₀, hn₀⟩ :=
    Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple _ (ι ≫ g) hD
      (SheafOfModules.unit D.ringCatSheaf) hOcoh
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 := isZero_cohomologyOverField_of_isZero_rightDerived k (ι ≫ g) _ 1
    (hn₀ n 1 hn Nat.one_pos)
  let e1 : ((𝟙_ D.Modules) ⊗ KLOS.tpow D ((Scheme.Modules.pullback ι).obj L) n) ≅
      (Scheme.Modules.pullback ι).obj (tensorPowModule Y L (n : ℤ)) :=
    (λ_ (KLOS.tpow D ((Scheme.Modules.pullback ι).obj L) n)) ≪≫
      KLOS.Gen.tpowIso ((Scheme.Modules.pullback ι).obj L) n ≪≫
      (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso ι L n).symm
  have h2 : IsZero (cohomologyOverField k (ι ≫ g)
      ((Scheme.Modules.pullback ι).obj (tensorPowModule Y L (n : ℤ))) 1) :=
    h1.of_iso (cohomologyOverFieldIso k (ι ≫ g) e1.symm 1)
  exact h2.of_iso (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k ι g _ 1).symm

end KLOS.P648.NM

end

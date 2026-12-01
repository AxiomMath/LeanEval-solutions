module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Gen.PullbackSecMul

set_option maxSynthPendingDepth 3

/-!
# Cross-multiplied local ratio relations for `mulSections`

If `q • σ₂|_V = p • σ₁|_V` then the same holds for the products with any fixed section, on either
side (the Stacks versions need `σ₂|_V = y • σ₁|_V`, i.e. an invertible coefficient).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Gen

open Stacks.AlgebraicGeometry.ProjChartFromRatios (mulSections resTop_mulSections mulSections_comm)
open Stacks.TensorPowers (natTensorPow)
open Stacks.TensorPowerTrivialize (resTop)
open Stacks.GradedSections (powCongr)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {Y : Scheme.{u}} (M : Y.Modules) [IsInvertibleModule Y M]

theorem mulSections_cross_right {n m : ℕ} (s : Γ(natTensorPow M n, ⊤))
    {t u : Γ(natTensorPow M m, ⊤)} {V : Y.Opens} {p q : Γ(Y, V)}
    (h : q • resTop (natTensorPow M m) t V = p • resTop (natTensorPow M m) u V) :
    q • resTop (natTensorPow M (n + m)) (mulSections M s t) V
      = p • resTop (natTensorPow M (n + m)) (mulSections M s u) V := by
  rw [resTop_mulSections, resTop_mulSections, ← Scheme.Modules.Hom.app_smul,
    ← Scheme.Modules.Hom.app_smul, h]

theorem mulSections_cross_left {n m : ℕ} {s u : Γ(natTensorPow M n, ⊤)}
    (t : Γ(natTensorPow M m, ⊤)) {V : Y.Opens} {p q : Γ(Y, V)}
    (h : q • resTop (natTensorPow M n) s V = p • resTop (natTensorPow M n) u V) :
    q • resTop (natTensorPow M (n + m)) (mulSections M s t) V
      = p • resTop (natTensorPow M (n + m)) (mulSections M u t) V := by
  have key : ∀ v : Γ(natTensorPow M n, ⊤),
      resTop (natTensorPow M (n + m)) (mulSections M v t) V
        = (powCongr M (Nat.add_comm m n)).app V
            (resTop (natTensorPow M (m + n)) (mulSections M t v) V) := fun v => by
    rw [← Stacks.TensorPowerTrivialize.resTop_app, mulSections_comm]
  rw [key s, key u, ← Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.app_smul,
    mulSections_cross_right M t h]

end KLOS.Gen

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafBridge
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Reduced
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
public import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.BaseChange
public import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse
public import StacksFrontier.AlgebraicGeometry.VanishingSystemImmersion.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import StacksFrontier.AlgebraicGeometry.InvertiblePullback.Basic

set_option maxSynthPendingDepth 3

/-!
# Restricting a very ample model to `Z(f)` and applying Bertini

For a `VeryAmpleModel Mo` and `f : L κ E` we write `Zf = Z(e f) ⊂ X` (an ideal sheaf), restrict the
invertible module `Mo.M` to `Z(f)` along `ιf : Z(f) ⟶ X`, the sections `e (b i)` to
`s'ᵢ = ιf^* e(bᵢ)`, and apply `bertini_geometricallyReduced` to `Z(f)`, the restricted module, the
restricted sections: `Z(f) ⟶ X ⟶ ℙᴺ` is an immersion.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The ideal sheaf of the zero scheme `Z(f)` of a section `f ∈ L κ E`. -/
abbrev SheafModel.Zf (Mo : SheafModel S E) (f : L κ E) : X.IdealSheafData :=
  zeroScheme X Mo.M (Mo.e f)

/-- The restriction `𝒪(E)|_{Z(f)}`. -/
abbrev SheafModel.restr (Mo : SheafModel S E) (f : L κ E) : (Mo.Zf f).subscheme.Modules :=
  (Scheme.Modules.pullback (Mo.Zf f).subschemeι).obj Mo.M

instance (Mo : SheafModel S E) (f : L κ E) :
    SheafOfModules.IsInvertible (Mo.Zf f).subscheme.sheaf.obj
      (Mo.Zf f).subscheme.ringCatSheaf.property (Mo.restr f) :=
  Stacks.RingedSpace.modulePullback_isInvertible_algebraicGeometry
    (Mo.Zf f).subschemeι.toLRSHom.toShHom Mo.M Mo.inv

instance (Mo : SheafModel S E) (f : L κ E) :
    Stacks.Ample.IsInvertibleModule (Mo.Zf f).subscheme (Mo.restr f) :=
  Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback _ _

/-- The restricted basis sections `s'ᵢ = ιf^* e(bᵢ)`. -/
abbrev VeryAmpleModel.restrSec (Mo : VeryAmpleModel S E) (f : L κ E) (i : Fin (Mo.N + 1)) :
    Γ(Mo.restr f, ⊤) :=
  pullbackGlobalSections (Mo.Zf f).subschemeι Mo.M (Mo.e (Mo.b i))

/-- The zero scheme, inside `Z(f)`, of the restriction of `Σ ℓᵢ bᵢ`: `Z(f) ∩ Z(g)`. -/
abbrev VeryAmpleModel.Zhyp (Mo : VeryAmpleModel S E) (f : L κ E) (ℓ : Fin (Mo.N + 1) → κ) :
    (Mo.Zf f).subscheme.IdealSheafData :=
  zeroScheme (Mo.Zf f).subscheme (Mo.restr f)
    (KLOS.hyperplaneSection ((Mo.Zf f).subschemeι ≫ S.g) (Mo.restrSec f) ℓ)

/-- Bertini applied to `Z(f)` with the restricted sections. -/
theorem VeryAmpleModel.bertini_restrict [Infinite κ] (Mo : VeryAmpleModel S E) {f : L κ E}
    (hf : Mo.toSheafModel.IsReducedMember f) :
    ∃ U : Set (Fin (Mo.N + 1) → κ), IsZariskiOpen (k := κ) U ∧ U.Nonempty ∧
      ∀ ℓ ∈ U, ℓ ≠ 0 ∧
        GeometricallyReduced ((Mo.Zhyp f ℓ).subschemeι ≫ (Mo.Zf f).subschemeι ≫ S.g) ∧
        ∀ η : (Mo.Zf f).subscheme, closure {η} ∈ irreducibleComponents (Mo.Zf f).subscheme →
          η ∉ (Mo.Zhyp f ℓ).support := by
  set ιf := (Mo.Zf f).subschemeι
  haveI := locallyOfFiniteType_of_isProjectiveHom S.isProjective
  haveI := quasiCompact_of_isProjectiveHom S.isProjective
  haveI : GeometricallyReduced (ιf ≫ S.g) := hf.2
  have hs' := AlgebraicGeometry.generatesStalks_pullbackGlobalSections' ιf Mo.M _ Mo.generates
  haveI := Mo.immersion
  haveI : IsImmersion (Stacks.ProjectiveFromSections.toProjectiveSpaceOver (Mo.restrSec f) hs'
      (ιf ≫ S.g)) := by
    rw [← Stacks.SectionsVanishingOnSubscheme.comp_toProjectiveSpaceOver_self ιf _ Mo.generates S.g hs']
    infer_instance
  exact bertini_geometricallyReduced (ιf ≫ S.g) (Mo.restrSec f) hs'

end KLOS

end

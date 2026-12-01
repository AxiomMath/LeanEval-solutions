module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.G3.EtaleChi
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.HI.Basic
public import StacksFrontier.AlgebraicGeometry.ClosedImmersionEuler.Basic
public import StacksFrontier.AlgebraicGeometry.EulerCharIso.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic

set_option maxSynthPendingDepth 3

/-!
# Cohomology of `schemeTwist (i_* 𝒪_Z) H n` (S3c2)

For a closed immersion `i : Z ⟶ P` and an invertible `H` on `P`, the module
`i_*𝒪_Z ⊗ H^{⊗ n}` has the same `κ`-dimensional cohomology as `i^* (H^{⊗ n})` on `Z`
(projection formula and `finrank_cohomologyOverField_pushforward_of_isClosedImmersion`),
where `H^{⊗ n}` is `KLOS.HI.tw H n`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

namespace KLOS.Descent.Lnt.G3

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

local notation "𝒯" => BigFppfOver.toScheme B S hS

/-- `i_*𝒪_Z ⊗ H^n ≅ i_*(i^* (H^n))`, with `H^n = HI.tw H n`. -/
def pushforwardTwistIso {Z P : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (H : P.Modules)
    [SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 H] (n : ℤ) :
    ((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ P.presheaf
          (forget₂ CommRingCat RingCat) P.ringCatSheaf.2⟩).obj
        ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))).obj
      (Stacks.SheafOfModules.Invertible.tensorPower P.presheaf P.ringCatSheaf.2 H n) ≅
    (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj (KLOS.HI.tw H n)) :=
  Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso i _ _ ≪≫
    (Scheme.Modules.pushforward i).mapIso
      (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ _ ≪≫
        (Scheme.Modules.pullback i).mapIso
          (Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor _ _ _).symm)

/-- **S3c2.**  For a closed immersion `i_t : Z_t ⟶ P = Ũ_t` and an invertible `H_P` on `P`,
`dim_κ Hʲ(P, schemeTwist (i_*𝒪_{Z_t}) H_P n) = dim_κ Hʲ(Z_t, i_t^* H_P^n)`, where `H_P^n = HI.tw H_P n`
and `schemeTwist` is the twist used in `twistedEuler_eq_finsum_cohomologyOverField_twist`. -/
theorem cohomology_schemeTwist_pushforward (U : BigFppfOver B S hS) {Zt : Scheme.{u}}
    (i : Zt ⟶ (𝒯).obj U) [IsClosedImmersion i] (H : ((𝒯).obj U).Modules)
    [hH : SheafOfModules.IsInvertible ((𝒯).obj U).presheaf ((𝒯).obj U).ringCatSheaf.2 H]
    {κ : Type u} [Field κ] (f : (𝒯).obj U ⟶ Spec (.of κ)) (n : ℤ) (j : ℕ) :
    Module.finrank κ (cohomologyOverField κ f
      (schemeTwist U ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Zt.ringCatSheaf)) H n) j) =
    Module.finrank κ (cohomologyOverField κ (i ≫ f)
      ((Scheme.Modules.pullback i).obj (KLOS.HI.tw H n)) j) :=
  (finrank_cohomologyOverField_eq_of_iso κ f (pushforwardTwistIso i H n) j).trans
    (finrank_cohomologyOverField_pushforward_of_isClosedImmersion κ i f _ j).symm

end KLOS.Descent.Lnt.G3

end

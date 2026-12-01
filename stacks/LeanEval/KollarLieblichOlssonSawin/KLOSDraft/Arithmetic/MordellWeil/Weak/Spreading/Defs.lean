module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Spreading.Basic
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Spreading out an abelian variety: definitions

Setting: `A/K` a group scheme, `K'/K` a field extension, `R₁` a ring with `R₁`-algebra structure on
`K'`.  `restrictGrpObj R₂ 𝒢` is the base change of a group scheme over `Spec R₁` to `Spec R₂`
(for an `R₁`-algebra `R₂`), and `SpreadData R₁ A` is a group scheme over `Spec R₁` with generic
fibre `A_{K'}` (recorded by `GenericFibreG`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.MordellWeil.Weak.Spreading

open KLOS.MordellWeil.Weak

variable {K : Type u} [Field K]

/-- The scheme morphism `Spec R₂ ⟶ Spec R₁` induced by an algebra structure. -/
def specAlg (R₁ R₂ : Type u) [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] :
    Spec (.of R₂) ⟶ Spec (.of R₁) :=
  Spec.map (CommRingCat.ofHom (algebraMap R₁ R₂))

/-- The group scheme `𝒢 ×_{Spec R₁} Spec R₂` over `Spec R₂`. -/
abbrev restrictGrpObj {R₁ : Type u} [CommRing R₁] (R₂ : Type u) [CommRing R₂] [Algebra R₁ R₂]
    (𝒢 : Over (Spec (.of R₁))) [GrpObj 𝒢] : Over (Spec (.of R₂)) :=
  ((Over.pullback (specAlg R₁ R₂)).mapGrp.obj (.mk 𝒢)).X

instance restrictGrp {R₁ : Type u} [CommRing R₁] (R₂ : Type u) [CommRing R₂] [Algebra R₁ R₂]
    (𝒢 : Over (Spec (.of R₁))) [GrpObj 𝒢] : GrpObj (restrictGrpObj R₂ 𝒢) :=
  ((Over.pullback (specAlg R₁ R₂)).mapGrp.obj (.mk 𝒢)).grp

/-- **Spreading data** over `R₁`: a group scheme `𝒢/Spec R₁` whose generic fibre is `A_{K'}`. -/
structure SpreadData (K' : Type u) [Field K'] [Algebra K K'] (R₁ : Type u) [CommRing R₁] [Algebra R₁ K'] (A : Over (Spec (.of K)))
    [GrpObj A] where
  𝒢 : Over (Spec (.of R₁))
  [grp : GrpObj 𝒢]
  gen : GenericFibreG K' R₁ 𝒢 A

attribute [instance] SpreadData.grp

end KLOS.MordellWeil.Weak.Spreading

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.PowersProofs.Local
public import StacksFrontier.AlgebraicGeometry.SectionPowerOverOpen.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.Models.PicardTorsionInjective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Gen.Tpow

set_option maxSynthPendingDepth 3

/-!
# The power of a section of `tpow X L n` (helpers for `Powers.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors Stacks.Ample
  Stacks.TensorSectionPower MonoidalCategory

universe u

namespace KLOS.Lsim.PowersProofs

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X : Scheme.{u}}

/-- Functoriality of `powObj` in isomorphisms. -/
def powObjCongr {A B : X.Modules} (e : A ≅ B) : ∀ j : ℕ, powObj A j ≅ powObj B j
  | 0 => e
  | j + 1 => tensorIso (powObjCongr e j) e

variable (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `(L^n)^{⊗ (j+1)} ≅ L^{n (j+1)}`. -/
def powIso (n j : ℕ) : powObj (KLOS.tpow X L n) j ≅ KLOS.tpow X L (n * (j + 1)) :=
  powObjCongr (KLOS.Gen.tpowIso L n) j ≪≫ Stacks.SectionPowerOverOpen.powSectionOnIso L n j ≪≫
    (KLOS.Gen.tpowIso L (n * (j + 1))).symm

/-- The unit section of `L^0`. -/
def tpowZeroSec : Γ(KLOS.tpow X L 0, ⊤) := (1 : Γ(X, ⊤))

/-- The `k`-th power of a global section of `L^n`, as a section of `L^{n k}`. -/
def secPowAux (n : ℕ) (t : Γ(KLOS.tpow X L n, ⊤)) : (k : ℕ) → Γ(KLOS.tpow X L (n * k), ⊤)
  | 0 => tpowZeroSec L
  | j + 1 => (powIso L n j).hom.app ⊤ (Stacks.TensorSectionPower.secPow (KLOS.tpow X L n) t j)

end KLOS.Lsim.PowersProofs

end

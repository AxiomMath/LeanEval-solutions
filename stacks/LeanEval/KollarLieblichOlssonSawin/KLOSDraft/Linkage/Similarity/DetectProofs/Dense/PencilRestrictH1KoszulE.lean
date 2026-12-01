module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRestrictH1KoszulSheaf
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeIdealSheaf

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The cosection `⨁_j (A^{m'_j})^∨ ⟶ 𝒪_X` of the sections `s'_j`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits ZeroObject
open AlgebraicGeometry.Scheme.Modules

universe u

namespace KLOS.Lsim.Dense

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {X : Scheme.{u}} (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
  {c : ℕ} (m' : Fin c → ℕ) (s' : ∀ j, Γ(tpow X A (m' j), ⊤))

/-- `ℰ = ⨁_j (A^{m'_j})^∨`. -/
abbrev kE : X.Modules :=
  ⨁ fun j : Fin c => (Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (tpow X A (m' j)) : X.Modules)

/-- The cosection `φ = (ev_{s'_j})_j : ℰ ⟶ 𝒪_X`. -/
def kφ : kE A m' ⟶ SheafOfModules.unit X.ringCatSheaf :=
  biproduct.desc fun j => dualEvalHom (tpow X A (m' j)) (s' j)

end KLOS.Lsim.Dense

end

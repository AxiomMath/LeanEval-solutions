module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtBC
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtPicUAux

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `Pic U` torsion implies `Pic U_K` torsion for an open `U ⊆ ℙᵐ_k`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- **`Pic U` torsion ⇒ `Pic U_K` torsion**, for an open `U ⊆ ℙᵐ_k` and any field extension
`K ⊇ k`.  (`Pic ℙᵐ_K = ℤ·𝒪(1)` surjects onto `Pic U_K`, and `𝒪(1)` pulls back to `𝒪(1)`.) -/
theorem picU_torsion_baseChange {m : ℕ} (hm : 1 ≤ m) {U : Scheme.{u}} {j : U ⟶ Pn k m}
    [IsOpenImmersion j] (hPic : ∀ x : U.picardGroup, IsOfFinAddOrder x) :
    ∀ x : (bcK K (j ≫ Pn.toSpec k m)).picardGroup, IsOfFinAddOrder x :=
  picU_torsion_baseChange_aux K hm hPic

end KLOS.Descent.PnExt

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaves
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.ZariskiBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.Vanishing
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.NonCartierProof.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField

set_option maxSynthPendingDepth 3

/-!
# `open_isPair`: shared definitions

`IsVan k E x₀ V` is literally `KLOS.NicePencil.IsVanSub` of `NicePencil/Open.lean` (repeated here
so that the files of this directory do not import `Open.lean`; `Open.lean` imports them).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- `V` is the space of sections of `𝒪(E)` vanishing at `x₀` (same body as `IsVanSub`). -/
def IsVan (k : Type u) [Field k] [Algebra k X.functionField] (E : Div X) (x₀ : X)
    (V : Submodule k X.functionField) : Prop :=
  ∀ g : X.functionField, g ∈ V ↔ g ∈ L k E ∧ (g = 0 ∨ x₀ ∈ (divisorOf g + E).supp)

end KLOS.NicePencil.IsPairProof

end

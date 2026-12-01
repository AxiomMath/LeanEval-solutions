module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.AssemblyProofs.TPencilProof

set_option maxSynthPendingDepth 3

/-!
# `|D|_t` is a t-pencil (book Example 6.3.2)

From the nodes of `Core/Fibres.lean`: members are closures of connected components of
`fibre ∖ B`; (cover) every closed point lies in a fibre (properness: a closed point is never
horizontal since `F` is not algebraic over `k`) and fibres are covered by components (`N-V3`);
(almost irreducible) `N-V4` after passing to the relative algebraic closure (`N-R1`);
(inter_subset, inter_eq) `N-V5`, and distinct components of one fibre are separated by `B`;
(codimTwo) `N-V6`; (connected) a connected component `C` of `fibre ∖ B` satisfies
`C = tSupp A ∖ B` by `N-V3`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

/-- **N-T1 (book 6.3.2).** `|D|_t` is a t-pencil with base locus `pBase F`. -/
theorem isTPencilWith_pTPencil (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) : IsTPencilWith (pTPencil f F) (pBase f F) :=
  Pcore.isTPencilWith_pTPencil_aux hX F hF

end KLOS

end

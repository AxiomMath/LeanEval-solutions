module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Unique
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.TPencil

set_option maxSynthPendingDepth 3

/-!
# The base locus of the t-pencil of a pencil field is `pBase` (book 6.3.1)

`pTPencil f F` is a t-pencil with base locus `pBase f F` (`isTPencilWith_pTPencil`), has infinitely
many members (`IsTPencilWith.infinite`), and the base locus of such a t-pencil is unique
(`IsTPencilWith.base_unique`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg.Leaf

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

theorem eq_pBase_of_isTPencilWith_proof (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (hFc : F.IsRelClosed f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F) (B : Set X)
    (hB : IsTPencilWith 𝒟 B) : B = pBase f F := by
  subst h𝒟
  have hF' : IsTPencilWith (pTPencil f F) (pBase f F) := isTPencilWith_pTPencil hX F hF
  exact HP647.IsTPencilWith.base_unique (HP647.IsTPencilWith.infinite hX hF') hB hF'

end KLOS.P648.TDeg.Leaf

end

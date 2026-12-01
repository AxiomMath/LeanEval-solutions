module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Isogeny
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Product

set_option maxSynthPendingDepth 3

/-!
# A product of abelian varieties is an abelian variety (input, AV-A, easy)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

-- the instance `KLOS.AV.isAbelianVariety_tensor` comes from `Product.lean`

end KLOS.AV

end

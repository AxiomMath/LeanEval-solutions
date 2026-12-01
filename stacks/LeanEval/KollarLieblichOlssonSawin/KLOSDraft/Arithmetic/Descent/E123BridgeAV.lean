module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeAbelian

set_option maxSynthPendingDepth 3

/-!
# Base change of an abelian variety along a field map is an abelian variety
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace KLOS.Descent.E123

theorem isAbelianVariety_baseChangeOver {K K' : Type u} [Field K] [Field K'] (ι : K →+* K')
    (J : Over (Spec (CommRingCat.of K))) [GrpObj J] [IsCommMonObj J] [IsAbelianVariety K J] :
    IsAbelianVariety K' (KLOS.Descent.baseChangeOver ι J) := by
  letI : Algebra K K' := ι.toAlgebra
  exact AlgebraicGeometry.isAbelianVariety_pullbackObj (K := K') J

end KLOS.Descent.E123
end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.TraceDefs

set_option maxSynthPendingDepth 3

/-!
# `Spec K' ⟶ Spec R ⟶ Spec Fb`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Descent.E123

section Gen

variable (Fb K' R : Type u) [Field Fb] [Field K'] [CommRing R] [Algebra Fb R] [Algebra R K']
  [Algebra Fb K'] [IsScalarTower Fb R K']

/-- `Spec K' ⟶ Spec R` followed by `Spec R ⟶ Spec Fb` is `Spec K' ⟶ Spec Fb`. -/
theorem specK_comp : Spec.map (CommRingCat.ofHom (algebraMap R K')) ≫ specStruct Fb R =
    specStruct Fb K' :=
  by
    unfold specStruct
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [IsScalarTower.algebraMap_apply Fb R K']

end Gen

end KLOS.Descent.E123

end

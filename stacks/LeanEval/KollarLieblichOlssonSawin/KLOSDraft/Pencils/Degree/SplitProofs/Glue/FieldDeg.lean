module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Field

set_option maxSynthPendingDepth 3

/-!
# `[K(Y):K(X)] = rank_A B` (glue for `Split.fieldDeg_eq_finrank`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

namespace Split

theorem fieldDeg_eq_finrank_aux {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (hdom : π (genericPoint Y) = genericPoint X)
    (U : X.Opens) (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) (hV : IsAffineOpen (π ⁻¹ᵁ U)) :
    letI := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
    fieldDeg π hdom = Module.finrank Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := by
  haveI : Nonempty U := hne.to_subtype
  haveI : Nonempty (π ⁻¹ᵁ U) := nonempty_preimage_of_dominant π hdom U hne
  letI : Algebra Γ(X, U) Γ(Y, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  haveI := functionField_isFractionRing_of_isAffineOpen Y (π ⁻¹ᵁ U) hV
  letI : Algebra X.functionField Y.functionField := (fieldHom π hdom).toAlgebra
  letI : Algebra Γ(X, U) Y.functionField :=
    ((algebraMap Γ(Y, π ⁻¹ᵁ U) Y.functionField).comp (algebraMap Γ(X, U) Γ(Y, π ⁻¹ᵁ U))).toAlgebra
  haveI : IsScalarTower Γ(X, U) Γ(Y, π ⁻¹ᵁ U) Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  haveI : IsScalarTower Γ(X, U) X.functionField Y.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change Y.germToFunctionField (π ⁻¹ᵁ U) (π.appLE U (π ⁻¹ᵁ U) le_rfl x) =
        fieldHom π hdom (X.germToFunctionField U x)
      rw [fieldHom_germToFunctionField, Scheme.Hom.appLE_eq_app]
  exact IsFractionRing.finrank_eq Γ(X, U) X.functionField Γ(Y, π ⁻¹ᵁ U) Y.functionField

end Split

end KLOS

end

module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs

set_option maxSynthPendingDepth 3

/-!
# Field degree is invariant under open immersions (target)

Part of leaf 6 of the splitting argument. For integral schemes and a dominant `π : Y ⟶ X`,
composing with an open immersion `i : X ⟶ X₂` of integral schemes does not change the field
degree. Includes a stalk-map compatibility lemma for the composite.

## Main results
* `KLOS.Split.L6.stalkMap_comp_congr` : compatibility of stalk maps of `π ≫ i` with those of `π` and `i`.
* `KLOS.Split.L6.fieldDeg_comp_isOpenImmersion_right` : `fieldDeg (π ≫ i) = fieldDeg π`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Split.L6

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem stalkMap_comp_congr {X₂ : Scheme.{u}} (π : Y ⟶ X) (i : X ⟶ X₂) (y : Y) (x : X)
    (x₂ : X₂) (hx : π y = x) (hx₂ : (π ≫ i) y = x₂) (a : X₂.presheaf.stalk x₂) :
    ((π ≫ i).stalkMap y).hom ((X₂.presheaf.stalkCongr (Inseparable.of_eq hx₂.symm)).hom.hom a) =
      (π.stalkMap y).hom ((X.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom.hom
        ((i.stalkMap x).hom ((X₂.presheaf.stalkCongr
          (Inseparable.of_eq (show i x = x₂ by rw [← hx₂, ← hx]; rfl).symm)).hom.hom a))) := by
  subst hx
  subst hx₂
  simp [Scheme.Hom.stalkMap_comp]
  rfl

theorem fieldDeg_comp_isOpenImmersion_right {X₂ : Scheme.{u}} [IsIntegral X₂] (π : Y ⟶ X)
    (i : X ⟶ X₂) [IsOpenImmersion i] (h₁ : π (genericPoint Y) = genericPoint X)
    (h₂ : (π ≫ i) (genericPoint Y) = genericPoint X₂) :
    fieldDeg (π ≫ i) h₂ = fieldDeg π h₁ := by
  have hi : i (genericPoint X) = genericPoint X₂ := by rw [← h₂, ← h₁]; rfl
  let φ : X₂.functionField ≃+* X.functionField :=
    (X₂.presheaf.stalkCongr (Inseparable.of_eq hi.symm)).commRingCatIsoToRingEquiv.trans
      (asIso (i.stalkMap (genericPoint X))).commRingCatIsoToRingEquiv
  unfold fieldDeg
  letI := (fieldHom (π ≫ i) h₂).toAlgebra
  letI := (fieldHom π h₁).toAlgebra
  refine Algebra.finrank_eq_of_equiv_equiv φ (RingEquiv.refl _) ?_
  ext a
  have := stalkMap_comp_congr π i (genericPoint Y) (genericPoint X) (genericPoint X₂) h₁ h₂ a
  exact this.symm

end KLOS.Split.L6

end

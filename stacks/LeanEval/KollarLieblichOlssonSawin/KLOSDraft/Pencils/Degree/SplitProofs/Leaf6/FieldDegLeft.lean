module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf6.PrimesOver
public import StacksFrontier.AlgebraicGeometry.FiniteFactorization.Basic

set_option maxSynthPendingDepth 3

/-!
# Field degree is invariant under open immersions (source)

Part of leaf 6 of the splitting argument. For integral schemes and a dominant morphism
`π : Y₂ ⟶ X`, restricting along an open immersion `j : Y ⟶ Y₂` does not change the degree
`[K(Y) : K(X)]`.

## Main results
* `KLOS.Split.L6.fieldDeg_comp_isOpenImmersion_left` : `fieldDeg (j ≫ π) = fieldDeg π`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Split.L6

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- `[K(Y):K(X)]` is unchanged when precomposing with an open immersion of integral schemes. -/
theorem fieldDeg_comp_isOpenImmersion_left {Y₂ : Scheme.{u}} [IsIntegral Y₂] (j : Y ⟶ Y₂)
    [IsOpenImmersion j] (π : Y₂ ⟶ X) (h₂ : π (genericPoint Y₂) = genericPoint X)
    (h₁ : (j ≫ π) (genericPoint Y) = genericPoint X) :
    fieldDeg (j ≫ π) h₁ = fieldDeg π h₂ := by
  have hj : j (genericPoint Y) = genericPoint Y₂ := genericPoint_eq_of_isOpenImmersion j
  let e : Y₂.functionField ≃+* Y.functionField :=
    ((Y₂.presheaf.stalkCongr (Inseparable.of_eq hj.symm)) ≪≫
      (asIso (j.stalkMap (genericPoint Y)))).commRingCatIsoToRingEquiv
  have key : ∀ x, fieldHom (j ≫ π) h₁ x = e (fieldHom π h₂ x) := by
    intro x
    have := Scheme.Hom.stalkMap_congr_point π (genericPoint Y₂) (j (genericPoint Y)) hj.symm
    have h3 := congrArg (fun f => f.hom
      ((X.presheaf.stalkCongr (Inseparable.of_eq h₂.symm)).hom x)) this
    simp at h3
    have h4 := congrArg (j.stalkMap (genericPoint Y)).hom h3
    refine Eq.trans ?_ h4.symm
    simp only [fieldHom, e, RingHom.comp_apply]
    erw [Scheme.Hom.stalkMap_comp]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    refine congrArg _ ?_
    rw [TopCat.Presheaf.stalkCongr_hom]
    exact (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (TopCat.Presheaf.stalkSpecializes_comp (F := X.presheaf) _ _)) x).symm
  letI := (fieldHom (j ≫ π) h₁).toAlgebra
  letI := (fieldHom π h₂).toAlgebra
  let E : Y₂.functionField ≃ₐ[X.functionField] Y.functionField :=
    { e with commutes' := fun x => (key x).symm }
  exact E.toLinearEquiv.finrank_eq.symm

end KLOS.Split.L6

end

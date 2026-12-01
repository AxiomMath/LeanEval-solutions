module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Section16
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.Hodge.BertiniBase.ReducedAux

set_option maxSynthPendingDepth 3

/-!
# Reducedness inputs for the cutting chain
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.Hodge

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X]

/-- In characteristic `0`, the reduced integral subscheme `closure {w}` is geometrically reduced
(reduced + perfect field). -/
theorem geometricallyReduced_integralComponentAt [CharZero k] [LocallyOfFiniteType f] (w : X) :
    GeometricallyReduced ((Stacks.Chow.integralComponentAt w).subschemeι ≫ f) := by
  haveI := Stacks.Chow.isIntegral_integralComponentAt w
  infer_instance

attribute [local instance] Inv.isInvertible in
/-- **Generic reducedness of a cut.**  If the cut `closure {w} ∩ Z(t)` has generic point `w'`
(`w ∉ Z(t)`), `W` is a closed subscheme with `w' ∉ W` and the open part `(closure{w} ⊓ Z(t)) ∖ W`
is geometrically reduced (`offBaseHom`), then the effective Cartier divisor `cutDivisor L t w` on
`closure {w}` has a point over `w'` whose stalk is a field. -/
theorem exists_field_cutDivisor (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (t : Γ(L, ⊤)) (w w' : X)
    (hwt : w ∉ zeroSupp L t) (hcl : closure {w'} = closure {w} ∩ zeroSupp L t)
    (W : X.IdealSheafData) (hw'W : w' ∉ (W.support : Set X))
    (hred : GeometricallyReduced (KLOS.Bertini.offBaseHom f
      (Stacks.Chow.integralComponentAt w ⊔ Stacks.Chow.zeroSchemeOfSection X L t) W)) :
    ∃ ξ : (cutDivisor L t w).subscheme,
      ((cutDivisor L t w).subschemeι ≫ (Stacks.Chow.integralComponentAt w).subschemeι) ξ = w' ∧
        IsField ((cutDivisor L t w).subscheme.presheaf.stalk ξ) := by
  set A := Stacks.Chow.integralComponentAt w with hA
  set Z := Stacks.Chow.zeroSchemeOfSection X L t with hZ
  set V := A ⊔ Z with hV
  have hC : cutDivisor L t w = Z.comap A.subschemeι := rfl
  rw [hC]
  have hAs : (A.support : Set X) = closure {w} := by
    rw [hA]; exact Stacks.Chow.coe_support_integralComponentAt w
  -- (c) bridge
  have hP := Scheme.IdealSheafData.isPullback_subscheme_sup X A Z
  obtain ⟨e, he⟩ : ∃ e : V.subscheme ≅ (Z.comap A.subschemeι).subscheme,
      e.hom ≫ (Z.comap A.subschemeι).subschemeι ≫ A.subschemeι = V.subschemeι := by
    refine ⟨hP.isoPullback ≪≫ (Z.comapIso A.subschemeι).symm, ?_⟩
    simp
    rfl
  -- (a) the support of `V`
  have hrange : Set.range V.subschemeι = closure {w'} := by
    rw [Scheme.IdealSheafData.range_subschemeι, hV, Scheme.IdealSheafData.support_sup,
      TopologicalSpace.Closeds.coe_inf, hAs, hcl]
  have hw'range : w' ∈ Set.range V.subschemeι := by
    rw [hrange]; exact subset_closure rfl
  obtain ⟨ξ0, hξ0⟩ := hw'range
  -- (b)
  set U : V.subscheme.Opens := V.subschemeι ⁻¹ᵁ (W.support.compl : X.Opens) with hU
  have hξ0U : ξ0 ∈ U := by
    show V.subschemeι ξ0 ∈ ((W.support.compl : X.Opens) : Set X)
    rw [hξ0]; exact hw'W
  haveI : IsReduced (U : Scheme) := by
    exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
      (KLOS.Bertini.offBaseHom f V W)
  have hgen : IsGenericPoint ξ0 (Set.univ : Set V.subscheme) := by
    show closure {ξ0} = Set.univ
    rw [V.subschemeι.isClosedEmbedding.isInducing.closure_eq_preimage_closure_image,
      Set.image_singleton, hξ0, ← hrange]
    exact Set.preimage_range _
  have hfield := isField_stalk_of_isGenericPoint_of_open_reduced V.subscheme U ξ0 hgen hξ0U
  refine ⟨e.hom ξ0, ?_, ?_⟩
  · have := congrArg (fun g => g ξ0) he
    simpa [hξ0] using this
  · haveI : IsIso (e.hom.stalkMap ξ0) := IsOpenImmersion.instIsIsoCommRingCatStalkMap e.hom ξ0
    exact (asIso (e.hom.stalkMap ξ0)).commRingCatIsoToRingEquiv.isField hfield

end KLOS.P648.Hodge

end

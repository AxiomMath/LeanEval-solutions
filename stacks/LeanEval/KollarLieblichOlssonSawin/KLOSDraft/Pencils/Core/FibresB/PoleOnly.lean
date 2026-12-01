module

public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.CurveModel
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.ValuationCenter
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.PoleOrders
public import StacksFrontier.AlgebraicGeometry.Properties.NormalCodimensionOne

set_option maxSynthPendingDepth 3

/-!
# A function with a pole at one place only (cluster P-core, helper for `pFibre_eq_iUnion`)

Let `F/k` be a function field of one variable (finitely generated, transcendence degree one) and
`V ≠ F` a valuation subring of `F` containing `k` (a *place*). Then the complete curve `C` with
`k(C) = F` minus the point `p` of `V` is affine, so it carries a non-constant regular function:
there is `h ∈ F` with a pole at `V` and regular at every other place.

Plan: `Stacks.BombieriStepanov.exists_curve_model` gives a proper normal curve `M` with
`k(M) ≅ F`; `Stacks.BombieriStepanov.exists_curvePlace_mem_iff` identifies places with codimension
one points; `AlgebraicGeometry.isAffine_of_opens_ne_top_of_isProper_curve` makes `M ∖ {p}` affine;
`Scheme.exists_globalSection_of_forall_mem_range_stalk` + `isField_globalSections_of_isProper`
show that `Γ(M ∖ {p}) ⊄ 𝒪_{M,p}` (otherwise `Γ(M∖{p}) = Γ(M)` would be a field, but `M ∖ {p}` has
two points).
-/

@[expose] public noncomputable section

universe u

namespace KLOS.FibresB.PoleOnly

open AlgebraicGeometry CategoryTheory Order Stacks.BombieriStepanov

/-- On a proper curve with discrete valuation rings at its places, for every place `P` some
rational function is regular away from `P` but not at `P`. -/
theorem exists_scheme {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [IsIntegral X] [IsProper p] [IsCurve k p] [IsLocallyNoetherian X]
    (hdvr : ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x))
    (P : CurvePlace X) :
    ∃ g : X.functionField, (¬ ∃ a : X.presheaf.stalk P.1, algebraMap _ X.functionField a = g) ∧
      ∀ Q : CurvePlace X, Q ≠ P →
        ∃ a : X.presheaf.stalk Q.1, algebraMap _ X.functionField a = g := by
  classical
  have := hdvr P.1 P.2
  have hPη : P.1 ≠ genericPoint X := by
    intro h
    have hmax : IsMax (genericPoint X) := fun y _ => genericPoint_specializes y
    have := P.2
    rw [h, Order.coheight_eq_zero.mpr hmax] at this
    exact zero_ne_one this
  have hcl : IsClosed ({P.1} : Set X) :=
    Stacks.AlgebraicGeometry.AmpleDimensionOne.isClosed_singleton_of_ne_genericPoint X
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := p)) hPη
  set U : X.Opens := ⟨({P.1} : Set X)ᶜ, hcl.isOpen_compl⟩ with hUdef
  have hU : IsAffineOpen U := isAffineOpen_compl_singleton_of_isCurve k p inferInstance
    inferInstance hcl
  have hηU : genericPoint X ∈ U := fun h => hPη (Set.mem_singleton_iff.mp h).symm
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  -- sections over `U` are regular at every place other than `P`
  have hreg : ∀ (c : Γ(X, U)) (x : X), x ≠ P.1 → coheight x = 1 →
      ∃ a : X.presheaf.stalk x, algebraMap _ X.functionField a =
        algebraMap Γ(X, U) X.functionField c := by
    intro c x hx hcoh
    have := hdvr x hcoh
    exact exists_algebraMap_eq_of_ord_nonneg hcoh
      (zero_le_ord_germToFunctionField (U := U) (show x ∈ U from hx) c)
  by_contra hcon
  have hall : ∀ c : Γ(X, U), ∃ a : X.presheaf.stalk P.1,
      algebraMap _ X.functionField a = algebraMap Γ(X, U) X.functionField c := by
    intro c
    by_contra hc
    exact hcon ⟨_, hc, fun Q hQ => hreg c Q.1 (fun h => hQ (Subtype.ext h)) Q.2⟩
  -- hence every section over `U` is global
  have hglob : ∀ c : Γ(X, U), ∃ s : Γ(X, ⊤),
      X.presheaf.germ ⊤ (genericPoint X) trivial s = algebraMap Γ(X, U) X.functionField c := by
    intro c
    refine Scheme.exists_globalSection_of_forall_mem_range_stalk fun x => ?_
    by_cases hxP : x = P.1
    · subst hxP; exact hall c
    by_cases hxη : x = genericPoint X
    · subst hxη
      exact ⟨algebraMap Γ(X, U) X.functionField c, algebraMap_stalk_genericPoint _⟩
    · exact hreg c x hxP (IsCurve.coheight_eq_one p hxη)
  have hfield := Scheme.isField_globalSections_of_isProper p
  have hgerm : ∀ s : Γ(X, ⊤), X.presheaf.germ ⊤ (genericPoint X) trivial s =
      algebraMap (X.presheaf.stalk P.1) X.functionField (X.presheaf.germ ⊤ P.1 trivial s) := by
    intro s
    simp only [stalkFunctionFieldAlgebra, RingHom.algebraMap_toAlgebra]
    exact (congrArg (fun f => f.hom s) (TopCat.Presheaf.germ_stalkSpecializes X.presheaf
      (U := ⊤) trivial (genericPoint_specializes P.1))).symm
  have hsurj : ∀ z : X.functionField, ∃ a : X.presheaf.stalk P.1,
      algebraMap _ X.functionField a = z := by
    intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) z
    obtain ⟨sa, hsa⟩ := hglob a
    obtain ⟨sb, hsb⟩ := hglob b
    have hb0 : algebraMap Γ(X, U) X.functionField b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
    have hsb0 : sb ≠ 0 := by rintro rfl; rw [map_zero] at hsb; exact hb0 hsb.symm
    obtain ⟨t, ht⟩ := hfield.mul_inv_cancel hsb0
    refine ⟨X.presheaf.germ ⊤ P.1 trivial (sa * t), ?_⟩
    rw [← hgerm, map_mul, hsa, ← hsb, div_eq_mul_inv]
    congr 1
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, ht, map_one]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk P.1)
  have hπ0 : algebraMap (X.presheaf.stalk P.1) X.functionField π ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hπ.ne_zero
  obtain ⟨a, ha⟩ := hsurj (algebraMap (X.presheaf.stalk P.1) X.functionField π)⁻¹
  apply hπ.not_isUnit
  refine IsUnit.of_mul_eq_one a (IsFractionRing.injective (X.presheaf.stalk P.1)
    X.functionField ?_)
  rw [map_mul, ha, map_one, mul_inv_cancel₀ hπ0]

end KLOS.FibresB.PoleOnly

namespace KLOS.FibresB

theorem exists_pole_only_at {k K : Type u} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (hF : Algebra.trdeg k F = 1) [Algebra.EssFiniteType k F]
    (V : ValuationSubring F) (hV : V ≠ ⊤) (hk : ∀ c : k, algebraMap k F c ∈ V) :
    ∃ h : F, h ∉ V ∧ ∀ W : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ W) → W ≠ V → h ∈ W := by
  classical
  obtain ⟨M, p, _, _, _, _, hdvr, e, he⟩ := Stacks.BombieriStepanov.exists_curve_model k F hF
  have hes : ∀ c : k, e.symm ((AlgebraicGeometry.fieldToStalk p
      (genericPoint M)).hom c) = algebraMap k F c := fun c => by
    rw [← he, RingEquiv.symm_apply_apply]
  -- transport a place of `F` to the function field of `M`
  have place : ∀ W : ValuationSubring F, (∀ c : k, algebraMap k F c ∈ W) → W ≠ ⊤ →
      ∃ Q : Stacks.BombieriStepanov.CurvePlace M, ∀ f : F, f ∈ W ↔
        ∃ a : M.presheaf.stalk Q.1, algebraMap _ M.functionField a = e f := by
    intro W hkW hW
    let W' : ValuationSubring M.functionField := W.comap (e.symm : M.functionField →+* F)
    have hW' : W' ≠ ⊤ := by
      intro h
      apply hW
      refine eq_top_iff.2 fun f _ => ?_
      have : e f ∈ W' := h ▸ trivial
      simpa [W'] using this
    obtain ⟨Q, hQ⟩ := Stacks.BombieriStepanov.exists_curvePlace_mem_iff p hdvr W'
      (fun c => by simpa [W', hes c] using hkW c) hW'
    refine ⟨Q, fun f => ?_⟩
    rw [← hQ]
    simp [W']
  obtain ⟨P, hP⟩ := place V hk hV
  obtain ⟨g, hgP, hgQ⟩ := PoleOnly.exists_scheme p hdvr P
  refine ⟨e.symm g, fun h => hgP (by simpa using (hP _).1 h), fun W hkW hWV => ?_⟩
  by_cases hW : W = ⊤
  · exact hW ▸ trivial
  obtain ⟨Q, hQ⟩ := place W hkW hW
  have hQP : Q ≠ P := by
    rintro rfl
    exact hWV (by ext f; exact (hQ f).trans (hP f).symm)
  exact (hQ _).2 (by simpa using hgQ Q hQP)

end KLOS.FibresB

end

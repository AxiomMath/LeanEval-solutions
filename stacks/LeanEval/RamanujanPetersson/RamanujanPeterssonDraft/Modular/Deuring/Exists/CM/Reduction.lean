module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Reduction.RationalHom
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.EllipticCurve.Reduction.AlgClosed

set_option maxSynthPendingDepth 3

/-!
# Node CM-RED: reducing a rational endomorphism and its quadratic relation

`K` algebraically closed, `v` a valuation on `K` with valuation ring `A`, `E / K` with a good model
`C • E = E₁ ⊗ K` over `A`. Transport `β` along the change of variables
(`isRationalHom_addEquivVariableChange`, `IsRationalHom.comp`), reduce it
(`IsRationalHom.exists_reduction`, at the integral model of `C • E`), and push the quadratic
relation through the reduction homomorphism, which is surjective (`A` is Henselian,
`ValuationSubring.henselianLocalRing_of_isAlgClosed`).
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

/-- **Node CM-RED.** -/
theorem exists_reduced_rationalHom {K Γ₀ : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
    [DecidableEq (ResidueField v.valuationSubring)] (E : WeierstrassCurve K)
    (E₁ : WeierstrassCurve v.valuationSubring) (C : VariableChange K)
    (hC : C • E = E₁.map v.valuationSubring.subtype)
    (hΔ : (E₁.map (residue v.valuationSubring)).Δ ≠ 0)
    {β : E.toAffine.Point →+ E.toAffine.Point} (hβ : IsRationalHom β) (a b : ℤ)
    (hrel : ∀ P, β (β P) - a • β P + b • P = 0) :
    ∃ (W : WeierstrassCurve (ResidueField v.valuationSubring)) (_ : W.IsElliptic)
      (ν : W.toAffine.Point →+ W.toAffine.Point),
      IsRationalHom ν ∧ ∀ P, ν (ν P) - a • ν P + b • P = 0 := by
  classical
  have hC' : C • E = E₁⁄K := hC.trans (by ext <;> rfl)
  haveI hint : WeierstrassCurve.IsIntegral v.valuationSubring (C • E) := ⟨⟨E₁, hC'⟩⟩
  have hmodel : integralModel v.valuationSubring (C • E) = E₁ :=
    WeierstrassCurve.map_injective (Subtype.val_injective)
      ((baseChange_integralModel_eq v.valuationSubring (C • E)).trans hC')
  haveI : (integralModel v.valuationSubring (C • E)).IsElliptic := by
    rw [hmodel]
    refine ⟨?_⟩
    rw [WeierstrassCurve.map_Δ] at hΔ
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hΔ
  -- transport `β` to `C • E`
  let ι := Point.addEquivVariableChange E C
  let μ : (C • E).toAffine.Point →+ (C • E).toAffine.Point :=
    (ι.symm.toAddMonoidHom.comp β).comp ι.toAddMonoidHom
  have hμ : IsRationalHom μ :=
    (isRationalHom_addEquivVariableChange E C).comp
      (hβ.comp (isRationalHom_addEquivVariableChange_symm E C))
  have hμrel : ∀ P, μ (μ P) - a • μ P + b • P = 0 := by
    intro P
    have h := congrArg ι.symm (hrel (ι P))
    simp only [map_add, map_sub, map_zsmul, map_zero, AddEquiv.symm_apply_apply] at h
    simpa [μ] using h
  haveI := ValuationSubring.isAlgClosed_residueField' v.valuationSubring
  obtain ⟨ν, hν, hcomm⟩ := hμ.exists_reduction v
  refine ⟨_, inferInstance, ν, hν, fun Q => ?_⟩
  obtain ⟨P, rfl⟩ := Point.reductionHom_surjective v (W := (C • E).toAffine) Q
  have e : ν (ν (Point.reductionHom v P)) - a • ν (Point.reductionHom v P) +
      b • Point.reductionHom v P = Point.reductionHom v (μ (μ P) - a • μ P + b • P) := by
    rw [map_add, map_sub, map_zsmul, map_zsmul, hcomm, hcomm]
  rw [e, hμrel, map_zero]

end RamanujanPetersson.CM

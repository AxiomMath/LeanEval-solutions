module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddDensityExchange
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidualHalfLineFold

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOddResidualCriterion
open Classical Complex MeasureTheory Set BoundaryFixedScalarExpansion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (ho : Odd q) (hprim : χ.IsPrimitive) (hχ : χ^2≠1)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}]
include hq ho hprim hχ

/-- The two actual distinguished orientations suffice for the original LOW residual
integral; all other atom channels remain nonnegative after justified finite exchange. -/
theorem low (hne : q≠1) (T : ℝ) (hT : 0<T)
    (hpair : ∀ t : ℝ,0<t→∃ A B : Σ ψ : DirichletCharacter ℂ q,
      {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},A≠B ∧
        (∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1 A.2.val
          (BoundaryFiniteNorm.squared A.2.val) T p t)=
            (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ t ∧
        (∑' p,AllCuspAFEAtomDensity.lowTerm χ B.1 B.2.val
          (BoundaryFiniteNorm.squared B.2.val) T p t)=
            (2*Real.pi:ℂ)⁻¹*InfiniteWeightedAFESpectral.sixth T χ (-t)) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.lowDensity χ T t).re := by
  rw [AllCuspResidualHalfLineFold.low_integral χ hχ T hT hprim]
  have hi := (AllCuspResidualHalfLineFold.low_integrable χ hχ T hT hprim).integrableOn
    (s:=Ioi (0:ℝ))
  have he : (∫ t in Ioi (0:ℝ),AllCuspResidualHalfLineFold.low χ T t).re=
      ∫ t in Ioi (0:ℝ),(AllCuspResidualHalfLineFold.low χ T t).re := (integral_re hi).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨A,B,hAB,hA,hB⟩ := hpair t ht
  have H := AllCuspOddDensityExchange.low_two_le χ hq ho hprim hne T t A B hAB
  rw [hA,hB] at H
  change 0≤(AllCuspInfiniteAFEDensity.low χ T t-
    (2*Real.pi:ℂ)⁻¹*(InfiniteWeightedAFESpectral.sixth T χ t+
      InfiniteWeightedAFESpectral.sixth T χ (-t))).re
  rw [mul_add,sub_re,add_re]
  exact sub_nonneg.mpr H

/-- The two actual distinguished orientations suffice for the original SHORT residual
integral; all other atom channels remain nonnegative after justified finite exchange. -/
theorem short (hne : q≠1) (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T)
    (hpair : ∀ t : ℝ,0<t→∃ A B : Σ ψ : DirichletCharacter ℂ q,
      {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},A≠B ∧
        (∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1 A.2.val
          (BoundaryFiniteNorm.squared A.2.val) T Δ p t)=
            (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ t ∧
        (∑' p,AllCuspAFEAtomDensity.shortTerm χ B.1 B.2.val
          (BoundaryFiniteNorm.squared B.2.val) T Δ p t)=
            (2*Real.pi:ℂ)⁻¹*InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t)) :
    0≤(∫ t : ℝ,AllCuspInfiniteAFEResidual.shortDensity χ T Δ t).re := by
  rw [AllCuspResidualHalfLineFold.short_integral χ hχ T Δ hΔ hT hprim]
  have hi := (AllCuspResidualHalfLineFold.short_integrable χ hχ T Δ hΔ hT hprim).integrableOn
    (s:=Ioi (0:ℝ))
  have he : (∫ t in Ioi (0:ℝ),AllCuspResidualHalfLineFold.short χ T Δ t).re=
      ∫ t in Ioi (0:ℝ),(AllCuspResidualHalfLineFold.short χ T Δ t).re := (integral_re hi).symm
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  obtain ⟨A,B,hAB,hA,hB⟩ := hpair t ht
  have H := AllCuspOddDensityExchange.short_two_le χ hq ho hprim hne T Δ t A B hAB
  rw [hA,hB] at H
  change 0≤(AllCuspInfiniteAFEDensity.short χ T Δ t-
    (2*Real.pi:ℂ)⁻¹*(InfiniteWeightedShortAFESpectral.sixth T Δ χ t+
      InfiniteWeightedShortAFESpectral.sixth T Δ χ (-t))).re
  rw [mul_add,sub_re,add_re]
  exact sub_nonneg.mpr H

end DirichletWeylBound.AllCuspOddResidualCriterion

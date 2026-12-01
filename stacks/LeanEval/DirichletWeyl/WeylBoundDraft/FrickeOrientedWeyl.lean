module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeOrientedEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.PointwiseExtraction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.VerticalGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaWeylEndpoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.ZetaPolynomial

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeOrientedWeyl
open Complex

/-- The existing genuine reflection and growth producers discharge weighted pointwise extraction. -/
theorem extraction_input : WeightedPointwiseExtraction :=
  PointwiseExtraction.weightedPointwiseExtraction_of_reflection_and_growth
    lFunctionReflectionBound
    (by
      intro q _ χ _ hχ
      obtain ⟨A,hA,B,hB,h⟩ := exists_vertical_exponential_growth χ hχ
      exact ⟨A,B,hA,hB,h⟩)

/-- The existing genuine polynomial estimate discharges the modulus-one zeta branch. -/
theorem zeta_input : ZetaWeylBound :=
  ZetaWeylEndpoint.zetaWeylBound_of_polynomial ZetaPolynomial.polynomialWeylBound

/-- Exact benchmark conclusion from only the two explicitly oriented moment producers. -/
theorem corollary_of_oriented (hLow : FrickeOrientedEndpoint.LowAboveThreshold)
    (hShort : FrickeOrientedEndpoint.ShortBound) (ε : ℝ) (hε : 0<ε) : ∃ C : ℝ,
      ∀ q (_hq : q.IsCubeFree') [NeZero q] (χ : DirichletCharacter ℂ q) (_hχ : χ.IsPrimitive) (t : ℝ),
        ‖χ.LFunction (1/2+I*t)‖≤C*q^(1/6+ε)*(1+|t|)^(1/6+ε) :=
  FrickeOrientedEndpoint.corollary_of_oriented_inputs hLow hShort extraction_input zeta_input ε hε

end DirichletWeylBound.FrickeOrientedWeyl

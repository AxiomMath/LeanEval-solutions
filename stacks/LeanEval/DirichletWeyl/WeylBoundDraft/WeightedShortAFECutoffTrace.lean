module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortAFEArithmeticLimit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFECutoffTrace
open Complex MeasureTheory Set Filter OriginalCubicSpectralBasis CubicAFEIndex OriginalWeightedShortAFETrace OriginalReflectionParity
open scoped Topology
variable (T Δ : ℝ) (hΔ : 1≤Δ) (hT : Δ^2≤T) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The actual discarded cusp series, normalized by the genuine arithmetic denominator. -/
def cuspError (B : Basis χ) (L : ℝ) (hL : 0≤L) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  FiniteSpectralCutoffTrace.cuspError B L hL (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)/(denominator p:ℂ)

/-- The actual discarded selected integral, with its original dt/(2pi) normalization. -/
def continuousError (hχ : χ^2≠1) (A Z : ℝ) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  FiniteSpectralCutoffTrace.continuousError χ hχ A Z (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)/(denominator p:ℂ)

/-- The literal complex residual pairing is retained with its correct arithmetic denominator. -/
def residual (hχ : χ^2≠1) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  inner ℂ (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (leftVector T Δ hΔ hT χ p)))
    (OriginalFrickeChannelParseval.residual χ hχ (evenPart χ (rightVector T Δ hΔ hT χ p)))/(denominator p:ℂ)

/-- True localized spectral contribution equals the already established cubic arithmetic term. -/
lemma localized_eq (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ)
    (p : EisensteinAFE.CubicIndex q) :
    (FiniteSpectralCutoffTrace.cusp B L hL (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p)+
      FiniteSpectralCutoffTrace.continuous χ hχ A Z (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p))/(denominator p:ℂ)=
      WeightedShortAFEArithmeticLimit.term T Δ B L hL A Z p := by
  rw [finite_cusp T Δ hΔ hT χ B L hL p,compact_continuous T Δ hΔ hT χ hχ A Z p]
  simp only [WeightedShortAFEArithmeticLimit.term,add_div,Finset.sum_div,integral_div,Complex.real_smul]
  ring

/-- The actual finite-cusp/compact-channel trace retains both projection errors and the residual. -/
theorem identity (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ)
    (p : EisensteinAFE.CubicIndex q) :
    WeightedShortAFEGeometry.geometry T Δ χ p/(denominator p:ℂ)=
      WeightedShortAFEArithmeticLimit.term T Δ B L hL A Z p+
      cuspError T Δ hΔ hT B L hL p+continuousError T Δ hΔ hT hχ A Z p+residual T Δ hΔ hT hχ p := by
  have H := congrArg (fun z : ℂ => z/(denominator p:ℂ))
    (FiniteSpectralCutoffTrace.identity B hχ L hL A Z (rightVector T Δ hΔ hT χ p) (leftVector T Δ hΔ hT χ p))
  rw [WeightedShortAFEGeometry.half_inner T Δ hΔ hT χ p] at H
  rw [←localized_eq T Δ hΔ hT B hχ L hL A Z p]
  simpa only [add_div,cuspError,continuousError,residual] using H

/-- Finite arithmetic summation is p-by-p, with the exact cubic factor four and no cross-index terms. -/
theorem finite_identity (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ)
    (s : Finset (EisensteinAFE.CubicIndex q)) :
    (∑p∈s,4*(WeightedShortAFEGeometry.geometry T Δ χ p/(denominator p:ℂ)))=
      (∑p∈s,4*WeightedShortAFEArithmeticLimit.term T Δ B L hL A Z p)+
      (∑p∈s,4*cuspError T Δ hΔ hT B L hL p)+
      (∑p∈s,4*continuousError T Δ hΔ hT hχ A Z p)+(∑p∈s,4*residual T Δ hΔ hT hχ p) := by
  simp_rw [identity T Δ hΔ hT B hχ L hL A Z,mul_add]
  simp only [Finset.sum_add_distrib]

/-- The corrected geometric combination is defined as a single arithmetic summand. -/
def corrected (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ)
    (p : EisensteinAFE.CubicIndex q) : ℂ :=
  WeightedShortAFEGeometry.geometry T Δ χ p/(denominator p:ℂ)-cuspError T Δ hΔ hT B L hL p-
    continuousError T Δ hΔ hT hχ A Z p-residual T Δ hΔ hT hχ p

lemma corrected_eq (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ)
    (p : EisensteinAFE.CubicIndex q) :
    corrected T Δ hΔ hT B hχ L hL A Z p=WeightedShortAFEArithmeticLimit.term T Δ B L hL A Z p := by
  rw [corrected,identity T Δ hΔ hT B hχ L hL A Z p]
  ring

/-- Absolute arithmetic convergence of the corrected expression holds at each fixed spectral localization. -/
lemma summable_norm (B : Basis χ) (hχ : χ^2≠1) (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    Summable (fun p => ‖corrected T Δ hΔ hT B hχ L hL A Z p‖) := by
  simpa only [corrected_eq] using WeightedShortAFEArithmeticLimit.summable_norm T Δ B L hL A Z

/-- Genuine localized moment is the arithmetic sum of the corrected geometric terms, with factor four. -/
theorem hasSum_four (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1)
    (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    HasSum (fun p => 4*corrected T Δ hΔ hT B hχ L hL A Z p)
      (OriginalFiniteFrickeMoment.moment B L hL (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ))
        A Z (fun t => AdmissibleShortTest.test T Δ (t:ℂ))) := by
  have hne : χ≠1 := fun h => hχ (by rw [h,one_pow])
  simpa only [corrected_eq] using WeightedShortAFEArithmeticLimit.hasSum_four T Δ B hprimitive hne L hL A Z

/-- The actual finite arithmetic traces converge while L,A,Z remain fixed. No separate raw-series limit is asserted. -/
theorem tendsto_finite_sums (B : Basis χ) (hprimitive : χ.IsPrimitive) (hχ : χ^2≠1)
    (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    Tendsto (fun s:Finset (EisensteinAFE.CubicIndex q) =>
      ∑p∈s,4*corrected T Δ hΔ hT B hχ L hL A Z p) atTop
      (𝓝 (OriginalFiniteFrickeMoment.moment B L hL (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ))
        A Z (fun t => AdmissibleShortTest.test T Δ (t:ℂ)))) := by
  simpa only [HasSum,SummationFilter.unconditional_filter] using hasSum_four T Δ hΔ hT B hprimitive hχ L hL A Z

end DirichletWeylBound.WeightedShortAFECutoffTrace

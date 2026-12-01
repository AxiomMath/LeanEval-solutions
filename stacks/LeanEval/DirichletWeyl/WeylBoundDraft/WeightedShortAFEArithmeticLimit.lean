module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedShortCubicNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFiniteFrickeMoment

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeightedShortAFEArithmeticLimit
open Real Complex MeasureTheory Set Filter OriginalCubicSpectralBasis CubicAFEIndex
open scoped Topology
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Literal normalized finite-cusp and compact-selected arithmetic term. Seed realization is separate. -/
def term (T Δ : ℝ) (B : Basis χ) (L : ℝ) (hL : 0≤L) (A Z : ℝ) (p : EisensteinAFE.CubicIndex q) : ℂ :=
  (∑j∈B.evenCutoff L hL,WeightedShortCubicNormalization.cuspProduct T Δ B p j/(denominator p:ℂ))+
    (2*Real.pi)⁻¹ • (∫t in Icc A Z,WeightedShortCubicNormalization.continuousProduct T Δ χ p t/(denominator p:ℂ))

/-- The normalization matches the existing genuine finite-cusp/compact-Fricke AFE exactly. -/
lemma term_eq (T Δ : ℝ) (B : Basis χ) (L : ℝ) (hL : 0≤L) (A Z : ℝ) (p : EisensteinAFE.CubicIndex q) :
    term T Δ B L hL A Z p=
      OriginalFiniteFrickeMoment.seriesTerm B L hL (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ))
        A Z (fun t => AdmissibleShortTest.test T Δ (t:ℂ)) p := by
  simp only [term,WeightedShortCubicNormalization.finite_cusp_afe,WeightedShortCubicNormalization.continuous_afe,
    OriginalFiniteFrickeMoment.seriesTerm,OriginalFiniteFrickeMoment.continuousScale,Complex.real_smul]

/-- Absolute arithmetic convergence at a fixed finite cusp cutoff and compact continuous interval. -/
lemma summable_norm (T Δ : ℝ) (B : Basis χ) (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    Summable (fun p => ‖term T Δ B L hL A Z p‖) := by
  simpa only [term_eq] using OriginalFiniteFrickeMoment.summable_norm B L hL
    (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ)) A Z
    (fun t => AdmissibleShortTest.test T Δ (t:ℂ))
    (AdmissibleShortTest.continuous_real T Δ).continuousOn

/-- The four from the true cubic AFE survives the actual absolutely convergent arithmetic limit. -/
theorem hasSum_four (T Δ : ℝ) (B : Basis χ) (hprimitive : χ.IsPrimitive) (hne : χ≠1)
    (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    HasSum (fun p => 4*term T Δ B L hL A Z p)
      (OriginalFiniteFrickeMoment.moment B L hL (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ))
        A Z (fun t => AdmissibleShortTest.test T Δ (t:ℂ))) := by
  have H := ((summable_norm T Δ B L hL A Z).of_norm.hasSum).mul_left 4
  rw [OriginalFiniteFrickeMoment.moment_eq_four_tsum B hprimitive hne L hL
    (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ)) A Z
    (fun t => AdmissibleShortTest.test T Δ (t:ℂ))
    (AdmissibleShortTest.continuous_real T Δ).continuousOn]
  simpa only [term_eq] using H

/-- Finite arithmetic sums converge to the genuine localized moment, with all cutoffs fixed. -/
theorem tendsto_finite_sums (T Δ : ℝ) (B : Basis χ) (hprimitive : χ.IsPrimitive) (hne : χ≠1)
    (L : ℝ) (hL : 0≤L) (A Z : ℝ) :
    Tendsto (fun s:Finset (EisensteinAFE.CubicIndex q) => 4*∑p∈s,term T Δ B L hL A Z p) atTop
      (𝓝 (OriginalFiniteFrickeMoment.moment B L hL (fun lam => (OriginalShortSpectralWeight.weight T Δ lam:ℂ))
        A Z (fun t => AdmissibleShortTest.test T Δ (t:ℂ)))) := by
  simpa only [HasSum,SummationFilter.unconditional_filter,Finset.mul_sum] using hasSum_four T Δ B hprimitive hne L hL A Z

end DirichletWeylBound.WeightedShortAFEArithmeticLimit

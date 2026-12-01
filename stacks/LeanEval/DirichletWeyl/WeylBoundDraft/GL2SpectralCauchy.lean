module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GL2SpectralStrip
public import LeanEval.DirichletWeyl.WeylBoundDraft.SpectralCauchy

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

open Complex Set MeasureTheory Filter
open scoped Topology

namespace DirichletWeylBound.GL2LargeMellinTail

lemma analyticAt_complex_integrand_real {q : ℕ} (χ : DirichletCharacter ℂ q) (j k : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (y v t : ℝ) :
    AnalyticAt ℂ (fun z => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v)) (t : ℂ) :=
  analyticAt_complex_integrand χ j k (by change |(t : ℂ).im| < 1/8; norm_num) hc y v

lemma hasDerivAt_spectral_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (j k n : ℕ)
    {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (y v t : ℝ) :
    HasDerivAt (iteratedDeriv n (fun u : ℝ =>
      GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)))
      (iteratedDeriv (n+1) (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t) t := by
  simpa only [complex_integrand_real] using SpectralCauchy.hasDerivAt_real_iteratedDeriv
    (analyticAt_complex_integrand_real χ j k hc y v) n t

lemma exists_spectral_jet_majorant (j k n : ℕ) {c : ℝ} (hc : -(1/4 : ℝ) ≤ c) (hc0 : c ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ), 0 < y → ∀ v : ℝ,
      ‖iteratedDeriv n (fun u : ℝ =>
        GL2AFEWeightFullDerivative.scaledIntegrand χ j k u y (AFEWeight.line c v)) t‖ ≤
        C*y^(-c)*Real.exp (20*(j : ℝ)*|t|)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2) := by
  obtain ⟨A,hA,hb⟩ := exists_raw_strip_majorant j k hc hc0
  refine ⟨((n.factorial : ℝ)*Real.exp (20*(j : ℝ))/(1/16 : ℝ)^n)*A, by positivity, ?_⟩
  intro q χ t y hy v
  have h := SpectralCauchy.norm_iteratedDeriv_real_le_strip
    (f := fun z => GL2ComplexWeight.scaledIntegrand χ j k z y (AFEWeight.line c v))
    (A := A*y^(-c)*(1+|v|)^k*Real.exp (-2*(j : ℝ)*v^2)) (L := 20*(j : ℝ))
    (by positivity) (by positivity)
    (fun z hz => analyticAt_complex_integrand χ j k hz hc y v)
    (fun z hz => by simpa only [mul_assoc, mul_left_comm, mul_comm] using hb χ z hz y hy v) n t
  simpa only [complex_integrand_real, mul_assoc, mul_left_comm, mul_comm] using h

end DirichletWeylBound.GL2LargeMellinTail

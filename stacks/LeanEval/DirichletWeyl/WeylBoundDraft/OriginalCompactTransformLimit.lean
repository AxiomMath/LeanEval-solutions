module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveSeedIntegralLimit
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeCommonBessel
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicSeedDiagonal
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalCompactTransformLimit
open Complex MeasureTheory Set Filter PositiveSeedApproximation PositiveHeightCutoff
open OriginalPoincareBessel OriginalFrickeCommonBessel
open scoped Topology ComplexConjugate

/-- The actual original K-transform of the explicit compact approximants has the correct limit
whenever the true noncompact defining integral is absolutely convergent. -/
theorem tendsto_transform (ν : ℂ) (m : ℤ) {f : ℝ→ℂ}
    (hi : IntegrableOn (fun y => f y/(y:ℂ)^2*conj (profile ν m y)) (Ioi 0)) :
    Tendsto (fun k : ℕ => transform ν m (approximation k f)) atTop (𝓝 (transform ν m f)) := by
  have h := PositiveSeedIntegralLimit.tendsto_pair
    (f:=f) (g:=fun y => conj (profile ν m y)/(y:ℂ)^2)
    (by simpa only [div_mul_eq_mul_div,mul_div_assoc] using hi)
  simpa only [transform,div_mul_eq_mul_div,mul_div_assoc] using h

/-- The diagonal term tends to the genuine noncompact vertical energy. -/
theorem tendsto_mass {f : ℝ→ℂ}
    (hi : IntegrableOn (fun y:ℝ => ‖f y‖^2/y^2) (Ioi 0)) :
    Tendsto (fun k : ℕ => HyperbolicSeedDiagonal.mass (approximation k f)) atTop
      (𝓝 (HyperbolicSeedDiagonal.mass f)) :=
  PositiveSeedIntegralLimit.tendsto_mass hi

/-- Pointwise convergence retains the original normalized Fricke density and Hecke polynomial. -/
theorem tendsto_density {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ) {f : ℝ→ℂ} (t : ℝ)
    (hi : IntegrableOn (fun y => f y/(y:ℂ)^2*conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    Tendsto (fun k : ℕ => ActualFrickeDensity.actualDensity χ t*weight (approximation k f) t*
      ‖heckePolynomial χ s a n t‖^2) atTop
      (𝓝 (ActualFrickeDensity.actualDensity χ t*weight f t*‖heckePolynomial χ s a n t‖^2)) := by
  have ht := (tendsto_transform (I*(t:ℂ)) 1 hi).norm.pow 2
  simpa only [weight] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)).mul tendsto_const_nhds

/-- Fatou passes the actual selected spectral density to the noncompact seed. It gives no
quotient-Hilbert convergence or uniform bound on the infinite geometric modulus sum. -/
theorem lintegral_density_le_liminf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ^2≠1) {κ : Type*} (s : Finset κ) (a : κ→ℂ) (n : κ→ℕ)
    (N : ℕ) (hN : 0<N) (hn : ∀i,0<n i) (hnN : ∀i,n i≤N)
    {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0))
    (hi : ∀t:ℝ,IntegrableOn (fun y => f y/(y:ℂ)^2*conj (profile (I*(t:ℂ)) 1 y)) (Ioi 0)) :
    (∫⁻t:ℝ,ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*weight f t*‖heckePolynomial χ s a n t‖^2)) ≤
      liminf (fun k : ℕ => ∫⁻t:ℝ,ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*
        weight (approximation k f) t*‖heckePolynomial χ s a n t‖^2)) atTop := by
  have hm (k : ℕ) : AEMeasurable (fun t:ℝ => ENNReal.ofReal
      (ActualFrickeDensity.actualDensity χ t*weight (approximation k f) t*‖heckePolynomial χ s a n t‖^2)) volume := by
    have h := OriginalFrickeCommonBessel.integrable_density χ s a n N hN hn hnN
      (approximation k f) (PositiveSeedApproximation.continuous k hf)
      (one_div_pos.mpr (radius_pos k)) (radius_pos k).le (PositiveSeedApproximation.support k f) hχ
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable h.aestronglyMeasurable.aemeasurable
  have ht (t : ℝ) := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_density χ s a n t (hi t))
  calc
    _ = ∫⁻t:ℝ,liminf (fun k : ℕ => ENNReal.ofReal (ActualFrickeDensity.actualDensity χ t*
        weight (approximation k f) t*‖heckePolynomial χ s a n t‖^2)) atTop := by
      apply lintegral_congr
      intro t
      exact (ht t).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le' hm

end DirichletWeylBound.OriginalCompactTransformLimit

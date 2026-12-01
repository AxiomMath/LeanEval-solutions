module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticMellinShift

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticMellinContour
open Complex Real MeasureTheory Set Filter QuadraticMellinKernel VerticalContour
open scoped Topology ContDiff ComplexConjugate

/-- The actual removable endpoint is included in the pole-free closed-strip shift. -/
lemma critical_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    verticalIntegral (kernel q φ ψ) (1 / 2) = verticalIntegral (kernel q φ ψ) (3 / 4) := by
  have hF : DifferentiableOn ℂ (kernel q φ ψ) {z | z.re ∈ uIcc (1 / 2 : ℝ) (3 / 4)} := by
    intro z hz
    simp only [mem_ofPred_eq, uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4), mem_Icc] at hz
    have hz1 : z ≠ 1 := by
      intro h
      have hh := hz.2
      norm_num [h] at hh
    exact ((((CompactScalarMellin.differentiable hφ.continuous ha hφs) (-z)).comp z
      differentiableAt_id.neg).mul
      (QuadraticMellinPair.differentiable_regularPair q (NeZero.ne q) ψ hψ hc hψs hz.1 hz1)).differentiableWithinAt
  apply vertical_integral_eq_of_horizontal_limits (kernel q φ ψ) (1 / 2) (3 / 4) hF
  · simpa only [EisensteinCriticalDomain.criticalPoint, mul_comm I, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using QuadraticMellinEdges.integrable_critical χ hχ φ ψ hφ hψ ha hc hφs hψs
  · simpa only [mul_comm I] using QuadraticMellinEdges.integrable_vertical χ hχ φ ψ hφ hψ ha hc hφs hψs
      (σ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
  · exact QuadraticMellinEdges.horizontal_tendsto_zero χ hχ φ ψ hφ hψ ha hc hφs hψs
      (by norm_num) (by norm_num) (by norm_num) tendsto_abs_atTop_atTop
  · exact QuadraticMellinEdges.horizontal_tendsto_zero χ hχ φ ψ hφ hψ ha hc hφs hψs
      (by norm_num) (by norm_num) (by norm_num) tendsto_abs_atBot_atTop

/-- The genuine compact Mellin contour acquires exactly the true constant-projection correction. -/
lemma contour_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    (2 * Real.pi : ℂ)⁻¹ * verticalIntegral (kernel q φ ψ) (5 / 4) -
      QuadraticConstantPairing.moment φ * conj (QuadraticConstantPairing.moment ψ) /
        (QuadraticConstantVector.covolume q : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * verticalIntegral (kernel q φ ψ) (1 / 2) := by
  have hp := QuadraticMellinShift.pole_shift χ hχ φ ψ hφ hψ ha hc hφs hψs
  rw [← critical_shift χ hχ φ ψ hφ hψ ha hc hφs hψs] at hp
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (by positivity : (0 : ℝ) < 2 * Real.pi))
  apply (mul_left_cancel₀ hπ)
  rw [mul_sub, mul_inv_cancel_left₀ hπ, mul_inv_cancel_left₀ hπ]
  linear_combination hp

end DirichletWeylBound.QuadraticMellinContour

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticPoincareMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticPoincareContour
open Complex Real MeasureTheory Set PoincareMellinSynthesis QuadraticMellinKernel VerticalContour
open scoped ContDiff ComplexConjugate

lemma gram_high {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    PoincareGram.gram χ 0 0 φ ψ = (2 * Real.pi : ℂ)⁻¹ * verticalIntegral (kernel q φ ψ) (5 / 4) := by
  rw [QuadraticPoincareMellin.gram_mellin χ hχ φ ψ hφ hψ ha hc hφs hψs (5 / 4) (by norm_num)]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  dsimp only [weight, verticalIntegral, kernel]
  rw [QuadraticMellinPair.regularPair_eq χ hχ ψ hψ hc hψs (by norm_num) (by
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh)]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm I]

/-- Genuine original Poincare Gram minus its true constant projection equals the full critical Mellin integral. -/
lemma gram_critical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (φ ψ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Icc a b) (hψs : Function.support ψ ⊆ Icc c d) :
    PoincareGram.gram χ 0 0 φ ψ - QuadraticConstantPairing.moment φ *
      conj (QuadraticConstantPairing.moment ψ) / (QuadraticConstantVector.covolume q : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ * verticalIntegral (kernel q φ ψ) (1 / 2) := by
  rw [gram_high χ hχ φ ψ hφ hψ ha hc hφs hψs]
  exact QuadraticMellinContour.contour_formula χ hχ φ ψ hφ hψ ha hc hφs hψs

end DirichletWeylBound.QuadraticPoincareContour

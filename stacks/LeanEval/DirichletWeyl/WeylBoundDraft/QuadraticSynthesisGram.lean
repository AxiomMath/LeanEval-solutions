module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticBoundedSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSpectralReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.ScalarFourierResolvent

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticSynthesisGram
open Complex MeasureTheory CompactSmoothL2Tests
open scoped ComplexConjugate FourierTransform

lemma fourier_test_ae (g : space) :
    ((𝓕 (toLp g) : H) : ℝ → ℂ) =ᵐ[volume] 𝓕 g.val := by
  rw [toLp_eq_schwartz, SchwartzMap.toLp_fourier_eq]
  exact ((𝓕 (CompactFourierPairing.schwartz g.val (smooth g) (support_bounds g))).coeFn_toLp 2 volume).trans
    (Filter.Eventually.of_forall (fun t => by rw [SchwartzMap.fourier_coe]; rfl))

lemma inner_test (g h : space) :
    inner ℂ (toLp h) (toLp g) = ∫ x : ℝ, g.val x * conj (h.val x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toLp_ae g,toLp_ae h] with x hx hy
  rw [hx,hy,RCLike.inner_apply]

lemma gram_tests {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (g h : space) :
    inner ℂ (QuadraticBoundedSynthesis.synthesis χ (toLp h))
      (QuadraticBoundedSynthesis.synthesis χ (toLp g)) =
    inner ℂ (toLp h) (toLp g) +
      inner ℂ (QuadraticSpectralReflection.operator χ hχ (𝓕 (toLp h))) (𝓕 (toLp g)) := by
  rw [QuadraticBoundedSynthesis.gram_tests χ hχ,inner_test,QuadraticSpectralReflection.inner_operator]
  congr 1
  apply integral_congr_ae
  filter_upwards [fourier_test_ae g,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (fourier_test_ae h),
    QuadraticReflectedGram.scattering_ae_actual χ hχ] with t hg hh hs
  rw [hg,hh,hs]

/-- Exact quadratic reflected Gram on all original L2 inputs, by dense-test extension. -/
theorem gram {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (G F : H) :
    inner ℂ (QuadraticBoundedSynthesis.synthesis χ F) (QuadraticBoundedSynthesis.synthesis χ G) =
    inner ℂ F G + inner ℂ (QuadraticSpectralReflection.operator χ hχ (𝓕 F)) (𝓕 G) := by
  have hc : Continuous (fun p : H × H =>
      inner ℂ (QuadraticBoundedSynthesis.synthesis χ p.1) (QuadraticBoundedSynthesis.synthesis χ p.2)) := by fun_prop
  have hd : Continuous (fun p : H × H => inner ℂ p.1 p.2 +
      inner ℂ (QuadraticSpectralReflection.operator χ hχ (ScalarFourierResolvent.transform p.1))
        (ScalarFourierResolvent.transform p.2)) := by fun_prop
  have hclosed := isClosed_eq hc hd
  have hdense : DenseRange (fun p : space × space => (toLp p.1,toLp p.2)) :=
    denseRange_toLp.prodMap denseRange_toLp
  exact isClosed_property hdense hclosed (fun p => gram_tests χ hχ p.2 p.1) (F,G)

end DirichletWeylBound.QuadraticSynthesisGram

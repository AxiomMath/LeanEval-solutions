module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticReflectedGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticSynthesisBound
open Complex Real MeasureTheory Set QuadraticReflectedGram CompactFourierPairing
open scoped FourierTransform ComplexConjugate ContDiff

lemma reflected_self_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g : ℝ → ℂ) (ξ : ℝ) :
    ‖reflected q g g ξ‖ ≤ (‖𝓕 g ξ‖ ^ 2 + ‖𝓕 g (-ξ)‖ ^ 2) / 2 := by
  rw [reflected, norm_mul, norm_mul, norm_conj]
  calc
    _ ≤ ‖𝓕 g ξ‖ * ‖𝓕 g (-ξ)‖ := mul_le_of_le_one_right (by positivity) (norm_scattering χ hχ ξ)
    _ ≤ _ := by nlinarith [sq_nonneg (‖𝓕 g ξ‖ - ‖𝓕 g (-ξ)‖)]

lemma norm_integral_reflected_self_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    ‖∫ ξ : ℝ, reflected q g g ξ‖ ≤ ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have hi := integrable_norm_sq g hg hs
  calc
    _ ≤ ∫ ξ : ℝ, (‖𝓕 g ξ‖ ^ 2 + ‖𝓕 g (-ξ)‖ ^ 2) / 2 :=
      norm_integral_le_of_norm_le ((hi.add hi.comp_neg).div_const 2)
        (Filter.Eventually.of_forall (reflected_self_bound χ hχ g))
    _ = ∫ ξ : ℝ, ‖𝓕 g ξ‖ ^ 2 := by
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_add hi hi.comp_neg, integral_neg_eq_self (fun ξ : ℝ => ‖𝓕 g ξ‖ ^ 2)]
      ring
    _ = _ := integral_norm_sq g hg hs

lemma norm_sq_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    ‖QuadraticConstantConsumer.value χ g hg.continuous hs‖ ^ 2 ≤ 2 * ∫ x : ℝ, ‖g x‖ ^ 2 := by
  have h := gram χ hχ g g hg hg hs hs
  rw [inner_self_eq_norm_sq_to_K, self_pair] at h
  change (‖QuadraticConstantConsumer.value χ g hg.continuous hs‖ : ℂ) ^ 2 =
    (((∫ x : ℝ, ‖g x‖ ^ 2) : ℝ) : ℂ) + ∫ ξ : ℝ, reflected q g g ξ at h
  rw [← Complex.ofReal_pow] at h
  have hr := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re] at hr
  have hb := norm_integral_reflected_self_le χ hχ g hg hs
  have he := Complex.re_le_norm (∫ ξ : ℝ, reflected q g g ξ)
  linarith

/-- Actual synthesis norm bound sqrt(2), proved from the reflected Gram rather than an isometry premise. -/
lemma norm_le_sqrt_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b) :
    ‖QuadraticConstantConsumer.value χ g hg.continuous hs‖ ≤
      Real.sqrt 2 * ‖(schwartz g hg hs).toLp 2 volume‖ := by
  have h := norm_sq_le χ hχ g hg hs
  rw [← norm_toLp_sq g hg hs] at h
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn : 0 ≤ Real.sqrt 2 * ‖(schwartz g hg hs).toLp 2 volume‖ := by positivity
  nlinarith [sq_nonneg (‖QuadraticConstantConsumer.value χ g hg.continuous hs‖ -
    Real.sqrt 2 * ‖(schwartz g hg hs).toLp 2 volume‖)]

/-- The actual reflected Fourier relation gives a null packet, including at level one. -/
lemma value_eq_zero_of_reflected_relation {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    (g : ℝ → ℂ) (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hs : Function.support g ⊆ Icc a b)
    (hrel : ∀ᵐ ξ : ℝ ∂volume, conj (𝓕 g ξ) + scattering q ξ * conj (𝓕 g (-ξ)) = 0) :
    QuadraticConstantConsumer.value χ g hg.continuous hs = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [QuadraticReflectedIntegral.inner_eq_integral χ hχ g g hg hg.continuous hs hs]
  apply integral_eq_zero_of_ae
  filter_upwards [hrel] with ξ hξ
  change 𝓕 g ξ * (conj (𝓕 g ξ) + scattering q ξ * conj (𝓕 g (-ξ))) = 0
  rw [hξ, mul_zero]

end DirichletWeylBound.QuadraticSynthesisBound

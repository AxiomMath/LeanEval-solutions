module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticSynthesisBound
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactSmoothL2Tests
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePoincareLinear
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticBoundedSynthesis
open Complex Real MeasureTheory Set CompactSmoothL2Tests CompactQuotientL2
open scoped ContDiff FourierTransform ComplexConjugate

/-- Smooth compact logarithmic functions give genuine positive compact Poincare seeds. -/
def profileMap : space →ₗ[ℂ] PositiveComplexL2Tests.space where
  toFun g := PositiveComplexL2Tests.ofBounds (QuadraticLogMoment.profile g.val)
    (QuadraticLogMoment.continuous_profile g.val (smooth g).continuous (support_bounds g))
    (Real.exp_pos (lower g)) (QuadraticLogMoment.support_profile g.val (support_bounds g))
  map_add' g h := by
    ext y
    change QuadraticLogMoment.profile (g.val + h.val) y =
      QuadraticLogMoment.profile g.val y + QuadraticLogMoment.profile h.val y
    simp only [QuadraticLogMoment.profile, LogarithmicInverseTests.unlift, LogarithmicL2Functions.lower]
    split_ifs <;> simp [Pi.add_apply, mul_add]
  map_smul' c g := by
    ext y
    change QuadraticLogMoment.profile (c • g.val) y = c * QuadraticLogMoment.profile g.val y
    simp only [QuadraticLogMoment.profile, LogarithmicInverseTests.unlift, LogarithmicL2Functions.lower]
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Original Poincare summation followed by its actual constant projection subtraction. -/
def testMap {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : space →ₗ[ℂ] DomainL2 q :=
  ((ContinuousLinearMap.id ℂ (DomainL2 q) - QuadraticConstantProjection.projection q).toLinearMap).comp
    ((PositivePoincareLinear.linear χ).comp profileMap)

lemma testMap_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (g : space) :
    testMap χ g = QuadraticConstantConsumer.value χ g.val (smooth g).continuous (support_bounds g) := by
  change PositivePoincareLinear.value χ (profileMap g) -
    QuadraticConstantProjection.projection q (PositivePoincareLinear.value χ (profileMap g)) = _
  rw [PositivePoincareLinear.value_eq χ (profileMap g) (Real.exp_pos (lower g))
    (QuadraticLogMoment.support_profile g.val (support_bounds g))]
  exact (QuadraticConstantProjection.subtracted_eq χ hχ _ _ _ _).symm

lemma norm_testMap_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (g : space) :
    ‖testMap χ g‖ ≤ Real.sqrt 2 * ‖toLp g‖ := by
  rw [testMap_eq χ hχ, toLp_eq_schwartz]
  exact QuadraticSynthesisBound.norm_le_sqrt_two χ hχ g.val (smooth g) (support_bounds g)

/-- Bounded synthesis on all of L²(R), with values in the original hyperbolic quotient L². -/
def synthesis {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : H →L[ℂ] DomainL2 q :=
  (testMap χ).extendOfNorm toLp

lemma synthesis_test {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (g : space) :
    synthesis χ (toLp g) = QuadraticConstantConsumer.value χ g.val (smooth g).continuous (support_bounds g) := by
  rw [synthesis, LinearMap.extendOfNorm_eq denseRange_toLp ⟨Real.sqrt 2, norm_testMap_le χ hχ⟩,
    testMap_eq χ hχ]

lemma norm_synthesis_apply_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (F : H) :
    ‖synthesis χ F‖ ≤ Real.sqrt 2 * ‖F‖ :=
  LinearMap.norm_extendOfNorm_apply_le denseRange_toLp _ (norm_testMap_le χ hχ) F

lemma norm_synthesis_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) :
    ‖synthesis χ‖ ≤ Real.sqrt 2 :=
  LinearMap.opNorm_extendOfNorm_le denseRange_toLp (Real.sqrt_nonneg 2) (norm_testMap_le χ hχ)

lemma projection_synthesis {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (F : H) :
    QuadraticConstantProjection.projection q (synthesis χ F) = 0 := by
  refine denseRange_toLp.induction ?_ ?_ F
  · intro x hx
    obtain ⟨g, rfl⟩ := hx
    rw [synthesis_test χ hχ]
    exact QuadraticConstantConsumer.projection_value χ hχ _ _ _
  · exact isClosed_eq ((QuadraticConstantProjection.projection q).continuous.comp (synthesis χ).continuous)
      continuous_const

/-- The bounded extension retains the exact original reflected Gram on its genuine dense tests. -/
lemma gram_tests {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (g h : space) :
    inner ℂ (synthesis χ (toLp h)) (synthesis χ (toLp g)) =
      (∫ x : ℝ, g.val x * conj (h.val x)) +
        ∫ ξ : ℝ, (𝓕 g.val ξ * conj (𝓕 h.val (-ξ))) * QuadraticScatteringScalar.scalar χ (2 * Real.pi * ξ) := by
  rw [synthesis_test χ hχ, synthesis_test χ hχ]
  exact QuadraticReflectedGram.gram_actual χ hχ g.val h.val (smooth g) (smooth h)
    (support_bounds g) (support_bounds h)

end DirichletWeylBound.QuadraticBoundedSynthesis

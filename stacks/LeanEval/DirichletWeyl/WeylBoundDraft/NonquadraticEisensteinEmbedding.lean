module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PositivePoincareLinear
public import LeanEval.DirichletWeyl.WeylBoundDraft.PositiveComplexL2Density
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticInfinityGram
public import Mathlib.Analysis.Normed.Operator.Extend

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NonquadraticEisensteinEmbedding
open Complex MeasureTheory CompactQuotientL2 PositiveComplexL2Tests PositivePoincareLinear
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2 ≠ 1)
include hχ

/-- The actual normalized Poincare Gram is the ordinary dy scalar product of the true test classes. -/
theorem inner_normalized (f g : space) :
    inner ℂ (normalized χ f) (normalized χ g) = inner ℂ (toLp f) (toLp g) := by
  have he (t : space) : normalized χ t =
      PoincareDomainL2.value χ 0 (fun y => (y:ℂ)*t.val y)
        (Complex.continuous_ofReal.mul (continuous t)) (lower_pos t)
        ((Function.support_mul_subset_right _ _).trans (support_bounds t)) :=
    value_eq χ (heightMul t) (lower_pos t)
      ((Function.support_mul_subset_right _ _).trans (support_bounds t))
  rw [he f,he g,NonquadraticInfinityGram.normalized_inner χ hχ g.val f.val (continuous g) (continuous f)
    (lower_pos g) (lower_pos f) (support_bounds g) (support_bounds f),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toLp_ae f,toLp_ae g] with y hf hg
  rw [hf,hg,RCLike.inner_apply]

/-- Norm equality is derived from the original Gram formula, not assumed. -/
theorem norm_normalized (f : space) : ‖normalized χ f‖ = ‖toLp f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).trans
    ((congrArg Complex.re (inner_normalized χ hχ f f)).trans
      (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm)

/-- A genuine complex-linear isometric embedding of the positive-axis dy L² space into original
quotient L². This is one nonquadratic Eisenstein channel, with no completeness assertion. -/
def embedding : H →ₗᵢ[ℂ] DomainL2 q :=
  (normalized χ).extendOfIsometry PositiveComplexL2Density.denseRange_toLp (norm_normalized χ hχ)

/-- The extension retains the exact original normalized compact Poincare series. -/
theorem embedding_toLp (f : space) : embedding χ hχ (toLp f) = normalized χ f :=
  LinearMap.extendOfIsometry_eq _ _ _ _

/-- Explicit characterization for arbitrary original continuous tests with positive finite support. -/
theorem embedding_compact (f : ℝ → ℂ) (hf : Continuous f) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support f ⊆ Set.Icc a b) :
    embedding χ hχ (toLp (ofBounds f hf ha hs)) =
      PoincareDomainL2.value χ 0 (fun y => (y:ℂ)*f y) (Complex.continuous_ofReal.mul hf) ha
        ((Function.support_mul_subset_right _ _).trans hs) := by
  rw [embedding_toLp]
  apply Lp.ext
  exact (normalized_ae χ (ofBounds f hf ha hs)).trans
    (PoincareDomainL2.value_ae χ 0 (fun y => (y:ℂ)*f y) (Complex.continuous_ofReal.mul hf) ha
      ((Function.support_mul_subset_right _ _).trans hs)).symm

/-- The embedding is uniquely characterized by its true compact positive test values. -/
theorem embedding_unique (J : H →ₗᵢ[ℂ] DomainL2 q)
    (hJ : ∀ f : space, J (toLp f) = normalized χ f) : J = embedding χ hχ := by
  apply LinearIsometry.coe_injective
  exact PositiveComplexL2Density.denseRange_toLp.equalizer J.continuous
    (embedding χ hχ).continuous (funext fun f => (hJ f).trans (embedding_toLp χ hχ f).symm)

/-- The isometric Eisenstein channel has closed range in the original Hilbert space. -/
theorem isClosed_range : IsClosed (Set.range (embedding χ hχ)) :=
  (embedding χ hχ).isometry.isClosedEmbedding.isClosed_range

end DirichletWeylBound.NonquadraticEisensteinEmbedding

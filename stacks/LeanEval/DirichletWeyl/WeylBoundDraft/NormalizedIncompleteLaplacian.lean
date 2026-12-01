module

public import LeanEval.DirichletWeyl.WeylBoundDraft.InfinityIncompleteSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalIncompleteLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.NonquadraticEisensteinEmbedding
public import LeanEval.DirichletWeyl.WeylBoundDraft.MellinLogLaplacian

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NormalizedIncompleteLaplacian
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus
open OriginalIncompleteEisenstein OriginalIncompleteLaplacian PositiveComplexL2Tests
open NonquadraticEisensteinEmbedding
open scoped ContDiff
variable {q : ℕ} [NeZero q]

/-- The genuine dy profile of the original density-cancelled smooth height test. -/
def profile (φ : PositiveTestSpace.space) : PositiveComplexL2Tests.space :=
  heightMul (ofReal φ.val φ.property.1.continuous φ.property.2.1 φ.property.2.2)

lemma profile_apply (φ : PositiveTestSpace.space) (y : ℝ) :
    (profile φ).val y=(y:ℂ)*(φ.val y:ℂ) := rfl

lemma height_profile (φ : PositiveTestSpace.space) :
    (heightMul (profile φ)).val = heightTest φ := by
  funext y
  simp only [heightMul_apply,profile_apply,heightTest,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

lemma smooth_profile (φ : PositiveTestSpace.space) : ContDiff ℝ ∞ (profile φ).val :=
  Complex.ofRealCLM.contDiff.mul (Complex.ofRealCLM.contDiff.comp φ.property.1)

/-- Actual original incomplete vector equals the genuine isometric-channel test value. -/
theorem embedding_profile (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (φ : PositiveTestSpace.space) :
    embedding χ hχ (toLp (profile φ))=OriginalIncompleteEisenstein.value χ 1 φ := by
  rw [embedding_toLp]
  let t := heightMul (profile φ)
  have hs : Function.support (heightTest φ)⊆Set.Icc (lower t) (upper t) := by
    rw [← height_profile φ]
    exact support_bounds t
  rw [InfinityIncompleteSeries.value_eq_poincare χ φ (lower_pos t) hs]
  apply Lp.ext
  refine (PositivePoincareLinear.normalized_ae χ (profile φ)).trans ?_
  have he : (fun y : ℝ => (y:ℂ)*(profile φ).val y)=heightTest φ := height_profile φ
  rw [he]
  exact (PoincareDomainL2.value_ae χ 0 (heightTest φ)
    (heightTest_properties φ).2.2.continuous (lower_pos t) hs).symm

/-- Literal dy differential profile of the actual original Laplacian. -/
lemma profile_lapTest (φ : PositiveTestSpace.space) :
    (profile (lapTest φ)).val=MellinLogLaplacian.vertical (profile φ).val := by
  funext y
  rw [profile_apply,lapTest_cast,
    MellinLogLaplacian.vertical_eq ((smooth_profile φ).differentiable (by simp))
      ((contDiff_infty_iff_deriv.mp (smooth_profile φ)).2.differentiable (by simp))]
  have he : (fun z : ℝ => (z:ℂ)*(profile φ).val z)=heightTest φ := height_profile φ
  rw [he]
  ring

/-- Exact original unbounded-domain action on the true Eisenstein channel's smooth tests. -/
theorem laplacian_embedding_profile (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)
    (φ : PositiveTestSpace.space) :
    ∃hd : embedding χ hχ (toLp (profile φ)) ∈
        AutomorphicLaplacian.Domain (character χ) (norm_character χ),
      AutomorphicLaplacian.laplacian (character χ) (norm_character χ)
        ⟨embedding χ hχ (toLp (profile φ)),hd⟩=
          embedding χ hχ (toLp (profile (lapTest φ))) := by
  simp only [embedding_profile χ hχ]
  exact laplacian_value χ 1 (InfinityIncompleteSeries.singular_one χ) φ

/-- On these actual original-domain tests the logarithmic profile has eigenvalue shift 1/4. -/
theorem log_profile_lapTest (φ : PositiveTestSpace.space) (r : ℝ) :
    MellinLogLaplacian.lift (profile (lapTest φ)).val r =
      -deriv (deriv (MellinLogLaplacian.lift (profile φ).val)) r+
        (1/4:ℂ)*MellinLogLaplacian.lift (profile φ).val r := by
  rw [profile_lapTest]
  exact MellinLogLaplacian.conjugacy_smooth (smooth_profile φ) r

end DirichletWeylBound.NormalizedIncompleteLaplacian

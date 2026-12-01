module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticPositiveIsometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticCuspidalSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticRange
open Classical Complex MeasureTheory Filter Topology CompactQuotientL2 AllCuspLogPackets
open AllCuspQuadraticPositiveIsometry AllCuspPositiveSchwartzData
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- The range of the newly constructed actual quadratic full-index positive isometry. -/
def range : Submodule ℂ (DomainL2 q) := (isometry χ hχ).toLinearMap.range

lemma closed_range : IsClosed (range χ hχ : Set (DomainL2 q)) :=
  (isometry χ hχ).isometry.isClosedEmbedding.isClosed_range

include hχ in
lemma inner_schwartz_one (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    inner ℂ (QuadraticConstantVector.oneVector q) (AllCuspQuadraticSchwartzSynthesis.wave χ g)=0 := by
  have hl := (tendsto_const_nhds (x:=QuadraticConstantVector.oneVector q)).inner (𝕜:=ℂ)
    (AllCuspQuadraticSchwartzSynthesis.tendsto_wave χ hχ g)
  have he (n : ℕ) : inner ℂ (QuadraticConstantVector.oneVector q)
      (AllCuspQuadraticSchwartzSynthesis.approximant χ g n)=0 :=
    AllCuspConstantSubtractedGram.orthogonal χ _
  exact tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall he)) tendsto_const_nhds

include hχ in
lemma inner_compact_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : SingularCusp χ→CompactSmoothL2Tests.space) :
    inner ℂ F (AllCuspQuadraticSynthesisLinear.linear χ g)=0 := by
  rw [AllCuspQuadraticSynthesisLinear.apply,AllCuspConstantSubtractedGram.synthesis,inner_sub_right,
    QuadraticConstantProjection.projection,NormalizedConstantProjection.projection_apply,
    inner_smul_right,QuadraticCuspidalSynthesis.inner_constant χ hχ F hF,mul_zero,sub_zero]
  change inner ℂ F (∑ i,AllCuspComplexLogPackets.packet χ i (AllCuspCompactSynthesis.test (g i)))=0
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact (AllCuspComplexLogPackets.annihilator_iff χ F).mpr hF _
    ⟨i,AllCuspCompactSynthesis.test (g i),rfl⟩

include hχ in
lemma inner_schwartz_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    inner ℂ F (AllCuspQuadraticSchwartzSynthesis.wave χ g)=0 := by
  have hl := (tendsto_const_nhds (x:=F)).inner (𝕜:=ℂ)
    (AllCuspQuadraticSchwartzSynthesis.tendsto_wave χ hχ g)
  have he (n : ℕ) : inner ℂ F (AllCuspQuadraticSchwartzSynthesis.approximant χ g n)=0 :=
    inner_compact_cusp χ hχ F hF (AllCuspSchwartzSynthesis.tests χ g n)
  exact tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall he)) tendsto_const_nhds

lemma inner_isometry_one (G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (QuadraticConstantVector.oneVector q) (isometry χ hχ G)=0 := by
  refine (denseRange_data χ).induction_on
    (p:=fun G=>inner ℂ (QuadraticConstantVector.oneVector q) (isometry χ hχ G)=0) G
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro g
  rw [isometry_schwartz,inner_smul_right,inner_schwartz_one χ hχ,mul_zero]

lemma inner_isometry_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ)
    (G : AllCuspPositiveL2Data.H χ) : inner ℂ F (isometry χ hχ G)=0 := by
  refine (denseRange_data χ).induction_on
    (p:=fun G=>inner ℂ F (isometry χ hχ G)=0) G
    (isClosed_eq (by fun_prop) continuous_const) ?_
  intro g
  rw [isometry_schwartz,inner_smul_right,inner_schwartz_cusp χ hχ F hF,mul_zero]

/-- Actual range containment; equality still requires the separate quadratic completeness proof. -/
lemma range_le : range χ hχ≤(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ ⊓
    (Submodule.span ℂ {QuadraticConstantVector.oneVector q})ᗮ := by
  rintro G ⟨g,rfl⟩
  constructor
  · apply ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.mem_orthogonal _).mpr
    intro F hF
    exact inner_isometry_cusp χ hχ F hF g
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_isometry_one χ hχ g)

end DirichletWeylBound.AllCuspQuadraticRange

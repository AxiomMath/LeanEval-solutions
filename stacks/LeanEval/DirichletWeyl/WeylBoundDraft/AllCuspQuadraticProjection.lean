module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticCompleteness
public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticRemainderConstant
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticProjection
open Classical Complex MeasureTheory Filter Topology CompactQuotientL2 AllCuspLogPackets
open AllCuspQuadraticPositiveIsometry
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

/-- The actual positive-frequency wave range in the original quotient Hilbert space. -/
def range : Submodule ℂ (DomainL2 q) := (isometry χ hχ).toLinearMap.range

lemma closed_range : IsClosed (range χ hχ : Set (DomainL2 q)) :=
  (isometry χ hχ).isometry.isClosedEmbedding.isClosed_range

/-- Actual bounded positive-frequency coefficient extraction, the adjoint of the proved wave map. -/
def restriction : DomainL2 q→L[ℂ] AllCuspPositiveL2Data.H χ :=
  IsometricChannelProjection.restriction (isometry χ hχ)

/-- Orthogonal projection onto the genuine positive-frequency range in original DomainL2. -/
def projection : DomainL2 q→L[ℂ] DomainL2 q :=
  IsometricChannelProjection.projection (isometry χ hχ)

lemma projection_apply (F : DomainL2 q) : projection χ hχ F=isometry χ hχ (restriction χ hχ F) := rfl

lemma restriction_isometry (F : AllCuspPositiveL2Data.H χ) : restriction χ hχ (isometry χ hχ F)=F :=
  IsometricChannelProjection.restriction_channel _ F

lemma projection_isometry (F : AllCuspPositiveL2Data.H χ) : projection χ hχ (isometry χ hχ F)=isometry χ hχ F :=
  IsometricChannelProjection.projection_channel _ F

lemma idempotent (F : DomainL2 q) : projection χ hχ (projection χ hχ F)=projection χ hχ F :=
  IsometricChannelProjection.idempotent _ F

lemma selfadjoint : (projection χ hχ).adjoint=projection χ hχ :=
  IsometricChannelProjection.selfadjoint _

lemma projection_range : (projection χ hχ).range=range χ hχ :=
  IsometricChannelProjection.range_eq _

lemma inner_restriction (F : DomainL2 q) (G : AllCuspPositiveL2Data.H χ) :
    inner ℂ (restriction χ hχ F) G=inner ℂ F (isometry χ hχ G) :=
  IsometricChannelProjection.inner_restriction _ F G

lemma inner_projection (F G : DomainL2 q) :
    inner ℂ (projection χ hχ F) (projection χ hχ G)=
      inner ℂ (restriction χ hχ F) (restriction χ hχ G) :=
  IsometricChannelProjection.inner_projected _ F G

lemma restriction_zero_iff (F : DomainL2 q) : restriction χ hχ F=0 ↔ F∈(range χ hχ)ᗮ := by
  change IsometricChannelProjection.restriction (isometry χ hχ) F=0 ↔ _
  rw [IsometricChannelProjection.restriction_eq_zero_iff,(range χ hχ).mem_orthogonal']
  constructor
  · rintro h _ ⟨G,rfl⟩
    exact h G
  · intro h G
    exact h _ ⟨G,rfl⟩

/-- The actual orthogonal complement is tested by original compact positive-frequency waves. -/
lemma projection_zero_iff (F : DomainL2 q) : projection χ hχ F=0 ↔ F∈(range χ hχ)ᗮ := by
  rw [projection_apply,←(isometry χ hχ).map_zero,(isometry χ hχ).injective.eq_iff]
  exact restriction_zero_iff χ hχ F

lemma projection_mem_range (F : DomainL2 q) : projection χ hχ F∈range χ hχ :=
  ⟨restriction χ hχ F,rfl⟩

lemma sub_projection_mem_orthogonal (F : DomainL2 q) : F-projection χ hχ F∈(range χ hχ)ᗮ := by
  apply (restriction_zero_iff χ hχ _).mp
  rw [map_sub,projection_apply,restriction_isometry,sub_self]

lemma projection_self_iff (F : DomainL2 q) : projection χ hχ F=F ↔ F∈range χ hχ := by
  constructor
  · intro h
    exact h ▸ projection_mem_range χ hχ F
  · rintro ⟨G,rfl⟩
    exact projection_isometry χ hχ G

lemma inner_restriction_right (F : DomainL2 q) (G : AllCuspPositiveL2Data.H χ) :
    inner ℂ G (restriction χ hχ F)=inner ℂ (isometry χ hχ G) F := by
  rw [←inner_conj_symm,inner_restriction,inner_conj_symm]

lemma projection_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    projection χ hχ F=0 := by
  apply (projection_zero_iff χ hχ F).mpr
  apply ((range χ hχ).mem_orthogonal' F).mpr
  rintro _ ⟨G,rfl⟩
  exact AllCuspQuadraticRange.inner_isometry_cusp χ hχ F hF G

lemma projection_remainder (F : DomainL2 q) :
    projection χ hχ (OriginalPoincareParseval.remainder χ F)=projection χ hχ F := by
  rw [OriginalPoincareParseval.remainder,map_sub,projection_cusp χ hχ _
    (OriginalPoincareParseval.project χ F).property,sub_zero]

/-- The genuine quadratic coefficient is the actual isometry adjoint. -/
abbrev coefficients (F : DomainL2 q) : AllCuspPositiveL2Data.H χ := restriction χ hχ F

lemma coefficients_eq (F : DomainL2 q) : coefficients χ hχ F=restriction χ hχ F := rfl

lemma coefficient_inner (F G : DomainL2 q) :
    inner ℂ (coefficients χ hχ F) (coefficients χ hχ G)=∑i : SingularCusp χ,∫t : ℝ,
      inner ℂ ((coefficients χ hχ F i).val t) ((coefficients χ hχ G i).val t) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun i _=>L2.inner_def _ _)

lemma projection_remainder_self (F : DomainL2 q)
    (hF : inner ℂ (QuadraticConstantVector.oneVector q) (OriginalPoincareParseval.remainder χ F)=0) :
    projection χ hχ F=OriginalPoincareParseval.remainder χ F := by
  rw [←projection_remainder χ hχ]
  apply (projection_self_iff χ hχ _).mpr
  change _∈AllCuspQuadraticRange.range χ hχ
  rw [AllCuspQuadraticCompleteness.range_eq]
  exact ⟨OriginalPoincareParseval.remainder_mem χ F,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hF⟩

/-- Actual full-continuous Gram on the original constant-orthogonal cusp remainders. -/
lemma remainder_inner (F G : DomainL2 q)
    (hF : inner ℂ (QuadraticConstantVector.oneVector q) (OriginalPoincareParseval.remainder χ F)=0)
    (hG : inner ℂ (QuadraticConstantVector.oneVector q) (OriginalPoincareParseval.remainder χ G)=0) :
    inner ℂ (OriginalPoincareParseval.remainder χ F) (OriginalPoincareParseval.remainder χ G)=
      inner ℂ (coefficients χ hχ F) (coefficients χ hχ G) := by
  rw [←projection_remainder_self χ hχ F hF,←projection_remainder_self χ hχ G hG,inner_projection]

end DirichletWeylBound.AllCuspQuadraticProjection

module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPositiveL2Isometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.IsometricChannelProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPositiveL2Projection
open Classical Complex MeasureTheory Filter Topology CompactQuotientL2 AllCuspLogPackets
open AllCuspPositiveL2Isometry
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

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
lemma restriction_zero_iff_compact (F : DomainL2 q) : restriction χ hχ F=0 ↔
    ∀ g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace,
      inner ℂ F (AllCuspCompactFrequency.wave χ g)=0 := by
  change IsometricChannelProjection.restriction (isometry χ hχ) F=0 ↔ _
  rw [IsometricChannelProjection.restriction_eq_zero_iff]
  constructor
  · intro h g
    have he := h (AllCuspPositiveL2Data.data χ g)
    rw [isometry_compact,inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  · intro h G
    refine (AllCuspPositiveL2Data.denseRange_data χ).induction_on
      (p:=fun G=>inner ℂ F (isometry χ hχ G)=0) G
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro g
    rw [isometry_compact,inner_smul_right,h,mul_zero]

lemma orthogonal_iff_compact (F : DomainL2 q) : F∈(range χ hχ)ᗮ ↔
    ∀ g : SingularCusp χ→AllCuspCompactFrequency.positiveSpace,
      inner ℂ F (AllCuspCompactFrequency.wave χ g)=0 :=
  (restriction_zero_iff χ hχ F).symm.trans (restriction_zero_iff_compact χ hχ F)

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

lemma inner_compact_synthesis_cusp (F : DomainL2 q)
    (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : SingularCusp χ→CompactSmoothL2Tests.space) :
    inner ℂ F (AllCuspCompactSynthesis.synthesis χ g)=0 := by
  change inner ℂ F (∑ i,AllCuspComplexLogPackets.packet χ i (AllCuspCompactSynthesis.test (g i)))=0
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact (AllCuspComplexLogPackets.annihilator_iff χ F).mpr hF _
    ⟨i,AllCuspCompactSynthesis.test (g i),rfl⟩

include hχ in
lemma inner_schwartz_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ)
    (g : SingularCusp χ→SchwartzMap ℝ ℂ) :
    inner ℂ F (AllCuspSchwartzSynthesis.wave χ g)=0 := by
  have hl := (tendsto_const_nhds (x:=F)).inner (𝕜:=ℂ) (AllCuspSchwartzSynthesis.tendsto_wave χ hχ g)
  have he (n : ℕ) : inner ℂ F (AllCuspSchwartzSynthesis.approximant χ g n)=0 :=
    inner_compact_synthesis_cusp χ F hF (AllCuspSchwartzSynthesis.tests χ g n)
  exact tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall he)) tendsto_const_nhds

/-- Every original cuspidal vector is orthogonal to the actual completed positive-frequency range. -/
lemma cusp_mem_orthogonal (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    F∈(range χ hχ)ᗮ := by
  apply (orthogonal_iff_compact χ hχ F).mpr
  intro g
  exact inner_schwartz_cusp χ hχ F hF (fun i=>AllCuspCompactFrequency.seed (g i).val)

lemma range_le_cusp_orthogonal : range χ hχ≤(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  intro G hG
  apply ((CuspidalZeroModeClosed.closedSubmodule χ).toSubmodule.mem_orthogonal G).mpr
  intro F hF
  exact ((range χ hχ).mem_orthogonal' F).mp (cusp_mem_orthogonal χ hχ F hF) G hG

lemma projection_cusp (F : DomainL2 q) (hF : F∈CuspidalZeroModeClosed.closedSubmodule χ) :
    projection χ hχ F=0 := (projection_zero_iff χ hχ F).mpr (cusp_mem_orthogonal χ hχ F hF)

end DirichletWeylBound.AllCuspPositiveL2Projection

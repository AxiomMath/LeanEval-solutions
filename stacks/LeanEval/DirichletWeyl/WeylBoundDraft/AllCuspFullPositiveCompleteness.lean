module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspSignedCompactSynthesis
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspAFEProjection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspFullPositiveCompleteness
open Classical Complex Set MeasureTheory CompactQuotientL2 AllCuspLogPackets
open AllCuspPositiveL2Projection
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

/-- Every original compact logarithmic Poincare packet belongs to the proved positive channel. -/
lemma packet_mem (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    AllCuspComplexLogPackets.packet χ i g∈range χ hχ := by
  let a : CompactSmoothL2Tests.space := ⟨g.val,g.property⟩
  have H := AllCuspSignedCompactSynthesis.schwartz_wave_mem χ hχ
    (fun j=>AllCuspWeightedCompactGram.schwartz ((Pi.single i a : SingularCusp χ→CompactSmoothL2Tests.space) j))
  rw [AllCuspSchwartzExtension.wave_eq_synthesis χ hχ,AllCuspCompactSynthesis.synthesis_single] at H
  exact H

/-- Full positive-frequency completeness in the original quotient Hilbert space. -/
theorem range_eq : range χ hχ=(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ := by
  apply le_antisymm (range_le_cusp_orthogonal χ hχ)
  rw [←AllCuspComplexLogPackets.closure_span χ]
  apply Submodule.topologicalClosure_minimal _ _ (closed_range χ hχ)
  apply Submodule.span_le.mpr
  rintro v ⟨i,g,rfl⟩
  exact packet_mem χ hχ i g

lemma projection_remainder (F : DomainL2 q) :
    projection χ hχ (OriginalPoincareParseval.remainder χ F)=OriginalPoincareParseval.remainder χ F := by
  apply (projection_self_iff χ hχ _).mpr
  rw [range_eq]
  exact OriginalPoincareParseval.remainder_mem χ F

/-- The full-positive orthogonal projection equals the actual cusp-complement projection. -/
lemma projection_eq_remainder (F : DomainL2 q) :
    projection χ hχ F=OriginalPoincareParseval.remainder χ F := by
  rw [←AllCuspAFEProjection.projection_remainder χ hχ,projection_remainder]

/-- Every original full-positive spectral defect vanishes, after the missing density proof. -/
theorem defect_zero (F : DomainL2 q) : AllCuspAFEProjection.defect χ hχ F=0 := by
  change OriginalPoincareParseval.remainder χ F-projection χ hχ (OriginalPoincareParseval.remainder χ F)=0
  rw [projection_remainder,sub_self]

lemma coefficients_eq (F : DomainL2 q) :
    AllCuspAFEProjection.coefficients χ hχ F=restriction χ hχ F := by
  apply (AllCuspPositiveL2Isometry.isometry χ hχ).injective
  change projection χ hχ (OriginalPoincareParseval.remainder χ F)=projection χ hχ F
  exact AllCuspAFEProjection.projection_remainder χ hχ F

/-- The actual complementary Gram is the inner product of all positive cusp coefficients. -/
lemma remainder_inner (F G : DomainL2 q) :
    inner ℂ (OriginalPoincareParseval.remainder χ F) (OriginalPoincareParseval.remainder χ G)=
      inner ℂ (AllCuspAFEProjection.coefficients χ hχ F) (AllCuspAFEProjection.coefficients χ hχ G) := by
  rw [←projection_eq_remainder χ hχ F,←projection_eq_remainder χ hχ G,inner_projection,
    coefficients_eq,coefficients_eq]

end DirichletWeylBound.AllCuspFullPositiveCompleteness

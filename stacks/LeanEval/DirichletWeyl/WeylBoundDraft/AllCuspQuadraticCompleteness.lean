module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticSignedSynthesis

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticCompleteness
open Classical Complex Set MeasureTheory CompactQuotientL2 AllCuspLogPackets
open AllCuspQuadraticRange
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2=1)

lemma packet_mem (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test) :
    AllCuspComplexLogPackets.packet χ i g-
      QuadraticConstantProjection.projection q (AllCuspComplexLogPackets.packet χ i g)∈range χ hχ := by
  let a : CompactSmoothL2Tests.space := ⟨g.val,g.property⟩
  have H := AllCuspQuadraticSignedSynthesis.schwartz_wave_mem χ hχ
    (fun j=>AllCuspWeightedCompactGram.schwartz ((Pi.single i a : SingularCusp χ→CompactSmoothL2Tests.space) j))
  rw [AllCuspQuadraticSchwartzExtension.wave_eq_synthesis χ hχ] at H
  change AllCuspConstantSubtractedGram.synthesis χ (Pi.single i a)∈range χ hχ at H
  rw [AllCuspConstantSubtractedGram.synthesis,AllCuspCompactSynthesis.synthesis_single] at H
  exact H

lemma projected_mem (F : DomainL2 q) (hF : F∈(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ) :
    F-QuadraticConstantProjection.projection q F∈range χ hχ := by
  let P : DomainL2 q→L[ℂ]DomainL2 q := ContinuousLinearMap.id ℂ (DomainL2 q)-QuadraticConstantProjection.projection q
  have hs : (CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ≤
      (range χ hχ).comap P.toLinearMap := by
    rw [←AllCuspComplexLogPackets.closure_span χ]
    apply Submodule.topologicalClosure_minimal _ _ ((closed_range χ hχ).preimage P.continuous)
    apply Submodule.span_le.mpr
    rintro v ⟨i,g,rfl⟩
    exact packet_mem χ hχ i g
  exact hs hF

/-- Genuine full quadratic positive-frequency completeness after removing the true constant vector. -/
theorem range_eq : range χ hχ=(CuspidalZeroModeClosed.closedSubmodule χ).toSubmoduleᗮ ⊓
    (Submodule.span ℂ {QuadraticConstantVector.oneVector q})ᗮ := by
  apply le_antisymm (range_le χ hχ)
  intro F hF
  have H := projected_mem χ hχ F hF.1
  have hc : inner ℂ (QuadraticConstantVector.oneVector q) F=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hF.2
  rw [QuadraticConstantProjection.projection,NormalizedConstantProjection.projection_apply,hc,
    zero_div,zero_smul,sub_zero] at H
  exact H

end DirichletWeylBound.AllCuspQuadraticCompleteness

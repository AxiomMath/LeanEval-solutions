module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.ProjectedGeneratorDensity
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (Q : E →L[𝕜] E) (hQ : IsIdempotentElem Q) (s : Set E)

include hQ in
/-- Continuous idempotent projection transports a generating family to generators of its true range. -/
theorem closure_span_image (hS : Q.range ≤ (Submodule.span 𝕜 s).topologicalClosure) :
    (Submodule.span 𝕜 (Q '' s)).topologicalClosure = Q.range := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,rfl⟩
    · exact ContinuousLinearMap.IsIdempotentElem.isClosed_range hQ
  · intro x hx
    have hfix : Q x=x := by
      obtain ⟨y,rfl⟩ := hx
      exact DFunLike.congr_fun hQ y
    have hm := Submodule.topologicalClosure_map Q (Submodule.span 𝕜 s)
    rw [Submodule.map_span] at hm
    exact hm ⟨x,hS hx,hfix⟩

end DirichletWeylBound.ProjectedGeneratorDensity
